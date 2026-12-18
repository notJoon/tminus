// Package spec parses, expands, and validates .spec.json verification suites
// and their SMT-LIB predicates. It has no dependency on Go ASTs or go/types.
package spec

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/ir"
)

// DefaultMaxLoopUnroll is the per-loop bound used when a case leaves max_loop_unroll unset.
const DefaultMaxLoopUnroll = 34

// PostPanicked is the postcondition symbol bound to whether the call sequence panicked.
const PostPanicked = "post_panicked"

// Outcome constrains whether a case's call sequence is expected to return or panic.
type Outcome string

const (
	OutcomeDefault Outcome = ""
	OutcomeReturns Outcome = "returns"
	OutcomeAny     Outcome = "any"
	OutcomePanics  Outcome = "panics"
)

// Valid reports whether o is a supported case outcome.
func (o Outcome) Valid() bool {
	switch o {
	case OutcomeDefault, OutcomeReturns, OutcomeAny, OutcomePanics:
		return true
	}
	return false
}

// Suite describes a .spec.json input file.
// Predicate strings use SMT-LIB across frontends.
type Suite struct {
	Implementors map[string][]string `json:"implementors,omitempty"`
	sourceRoot   string
	stdlib       bool
	SuiteName    string   `json:"suite_name"`
	PackageDir   string   `json:"package_dir"` // relative to the spec, or rooted at ${GOROOT} or ${GNO_DIR}
	Files        []string `json:"files,omitempty"`
	SMTDefs      []string `json:"smt_defs,omitempty"` // prepended to every spec's SMTDefs
	Specs        []Case   `json:"specs"`
}

// SourceRoot returns the root directory used to compute relative source paths,
// if one was resolved from ${GOROOT} or ${GNO_DIR}.
func (s *Suite) SourceRoot() string { return s.sourceRoot }

// IsStdlib reports whether the suite targets a Go standard library package via ${GOROOT}.
func (s *Suite) IsStdlib() bool { return s.stdlib }

// Filter returns a shallow copy of s containing only the case with the given ID.
func (s *Suite) Filter(id string) (*Suite, error) {
	i := slices.IndexFunc(s.Specs, func(c Case) bool { return c.ID == id })
	if i < 0 {
		return nil, fmt.Errorf("unknown spec id %q", id)
	}
	filtered := *s
	filtered.Specs = s.Specs[i : i+1]
	return &filtered, nil
}

// Case describes one verification case within a Suite.
type Case struct {
	sourcePath     string
	predicates     map[string]*Predicate
	OpaqueFunction []string            `json:"opaque_function,omitempty"`
	Opaque         []string            `json:"opaque,omitempty"`
	Contracts      map[string][]string `json:"contracts,omitempty"`
	RecursionDepth *int                `json:"recursion_depth,omitempty"`
	Observe        []string            `json:"observe,omitempty"`
	Outcome        Outcome             `json:"outcome,omitempty"`
	ID             string              `json:"id"`
	Description    string              `json:"description"`
	Expect         ir.Expect           `json:"expect,omitempty"`          // defaults to ir.ExpectUnsat
	MaxLoopUnroll  int                 `json:"max_loop_unroll,omitempty"` // defaults to DefaultMaxLoopUnroll
	CheckSafety    *bool               `json:"check_safety,omitempty"`    // default true
	SkipInit       bool                `json:"skip_init,omitempty"`       // skips init() funcs, globals still initialize
	SMTDefs        []string            `json:"smt_defs,omitempty"`        // `(define-fun ...)` or `(define-sort ...)`
	Decls          []Decl              `json:"decls"`
	Preconditions  []string            `json:"preconditions,omitempty"`
	Steps          []Step              `json:"steps"` // slice order is execution order
	Postconditions []string            `json:"postconditions"`
}

// Decl declares a symbolic input variable with Go type syntax.
type Decl struct {
	Name string `json:"name"`
	Type string `json:"type"` // Go type syntax
}

// Step calls a function or assigns a struct field in a Case.
type Step struct {
	Snapshot string   `json:"snapshot,omitempty"`
	Receiver string   `json:"receiver,omitempty"`
	Call     string   `json:"call,omitempty"`    // "F" or "T.M"
	Args     []string `json:"args,omitempty"`    // variable names or SMT expressions
	Returns  []string `json:"returns,omitempty"` // fresh names, "_" skips

	SetField   string `json:"set_field,omitempty"` // <var>.<field>
	FieldValue string `json:"field_value,omitempty"`
}

type casesPresent bool

func (seen *casesPresent) UnmarshalJSON(_ []byte) error {
	if *seen {
		return errors.New("duplicate cases field")
	}
	*seen = true
	return nil
}

func expandSpec(raw json.RawMessage, sourcePath string) ([]Case, error) {
	var entry struct {
		Cases casesPresent `json:"cases"`
	}
	if err := json.Unmarshal(raw, &entry); err != nil {
		return nil, err
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if !entry.Cases {
		var c Case
		if err := dec.Decode(&c); err != nil {
			return nil, err
		}
		c.sourcePath = sourcePath
		return []Case{c}, nil
	}
	var group struct {
		Decls []Decl `json:"decls"`
		Steps []Step `json:"steps"`
		Cases []struct {
			Case
			Decls json.RawMessage `json:"decls"`
			Steps json.RawMessage `json:"steps"`
		} `json:"cases"`
	}
	if err := dec.Decode(&group); err != nil {
		return nil, err
	}
	if len(group.Cases) == 0 {
		return nil, errors.New("cases must contain at least one case")
	}
	specs := make([]Case, 0, len(group.Cases))
	for i, child := range group.Cases {
		if child.Decls != nil || child.Steps != nil {
			return nil, fmt.Errorf("case %q cannot override decls or steps", child.ID)
		}
		c := child.Case
		c.sourcePath = fmt.Sprintf("%s.cases[%d]", sourcePath, i)
		c.Decls, c.Steps = group.Decls, group.Steps
		specs = append(specs, c)
	}
	return specs, nil
}

// Load reads a .spec.json file with strict field checking, validates raw SMT
// expressions, and resolves PackageDir (relative to path, or rooted at
// ${GOROOT} via `go env GOROOT` or ${GNO_DIR} via the GNO_DIR environment variable).
func Load(path string) (*Suite, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read spec %s: %w", path, err)
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()

	var suite Suite
	input := struct {
		*Suite
		Specs []json.RawMessage `json:"specs"`
	}{Suite: &suite}
	if err := dec.Decode(&input); err != nil {
		return nil, fmt.Errorf("parse spec %s: %w", path, err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return nil, fmt.Errorf("parse spec %s: trailing JSON content", path)
	}

	for i, raw := range input.Specs {
		sourcePath := fmt.Sprintf("specs[%d]", i)
		specs, err := expandSpec(raw, sourcePath)
		if err != nil {
			return nil, fmt.Errorf("parse spec %s: %s: %w", path, sourcePath, err)
		}
		suite.Specs = append(suite.Specs, specs...)
	}

	if err := resolvePackageDir(path, &suite); err != nil {
		return nil, err
	}
	validated, err := suite.Validate()
	if err != nil {
		return nil, fmt.Errorf("validate spec %s: %w", path, err)
	}
	return validated, nil
}

func resolvePackageDir(path string, suite *Suite) error {
	if strings.HasPrefix(suite.PackageDir, "${GOROOT}/") || suite.PackageDir == "${GOROOT}" {
		out, err := exec.Command("go", "env", "GOROOT").Output()
		if err != nil {
			return fmt.Errorf("spec %s: go env GOROOT: %w", path, err)
		}
		suite.stdlib = true
		suite.sourceRoot = strings.TrimSpace(string(out))
		if !filepath.IsAbs(suite.sourceRoot) {
			return fmt.Errorf("spec %s: go env GOROOT returned invalid root %q", path, suite.sourceRoot)
		}
		suite.PackageDir = filepath.Join(suite.sourceRoot, strings.TrimPrefix(suite.PackageDir, "${GOROOT}"))
		return nil
	}
	if strings.Contains(suite.PackageDir, "${GNO_DIR}") {
		gnoDir := os.Getenv("GNO_DIR")
		if gnoDir == "" {
			return fmt.Errorf("spec %s references ${GNO_DIR} with empty GNO_DIR", path)
		}
		root, err := filepath.Abs(gnoDir)
		if err != nil {
			return err
		}
		suite.sourceRoot = root
		suite.PackageDir = strings.ReplaceAll(suite.PackageDir, "${GNO_DIR}", root)
	}
	if suite.PackageDir == "" {
		return fmt.Errorf("spec %s: missing package_dir", path)
	}
	if !filepath.IsAbs(suite.PackageDir) {
		suite.PackageDir = filepath.Join(filepath.Dir(path), suite.PackageDir)
	}
	return nil
}
