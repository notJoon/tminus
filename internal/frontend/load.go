// Package frontend parses and type-checks Go/Gno sources into a TypedPackage
// using go/parser and go/types.
package frontend

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// TypedPackage is the frontend output and owns the unified go/types.Info across
// Pkg and every source-loaded dependency in Sources (including dependency-ordered
// InitOrder). AST nodes and types.Info keys stay inside this Go process and never
// cross the IR boundary.
type TypedPackage struct {
	Sources map[*types.Package]bool
	Fset    *token.FileSet
	Files   []*ast.File // root package files first, then dependency files in import order
	Pkg     *types.Package
	Info    *types.Info // Defs, Uses, Types, Selections, Instances and InitOrder drive lowering
}

type casesPresent bool

func (seen *casesPresent) UnmarshalJSON(_ []byte) error {
	if *seen {
		return errors.New("duplicate cases field")
	}
	*seen = true
	return nil
}

func expandSpec(raw json.RawMessage, sourcePath string) ([]VerificationSpec, error) {
	var entry struct {
		Cases casesPresent `json:"cases"`
	}
	if err := json.Unmarshal(raw, &entry); err != nil {
		return nil, err
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if !entry.Cases {
		var spec VerificationSpec
		if err := dec.Decode(&spec); err != nil {
			return nil, err
		}
		spec.sourcePath = sourcePath
		return []VerificationSpec{spec}, nil
	}
	var group struct {
		Decls []DeclSpec `json:"decls"`
		Steps []CallStep `json:"steps"`
		Cases []struct {
			VerificationSpec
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
	specs := make([]VerificationSpec, 0, len(group.Cases))
	for i, child := range group.Cases {
		if child.Decls != nil || child.Steps != nil {
			return nil, fmt.Errorf("case %q cannot override decls or steps", child.ID)
		}
		spec := child.VerificationSpec
		spec.sourcePath = fmt.Sprintf("%s.cases[%d]", sourcePath, i)
		spec.Decls, spec.Steps = group.Decls, group.Steps
		specs = append(specs, spec)
	}
	return specs, nil
}

// LoadSuiteSpec reads a .spec.json file with strict field checking, validates
// raw SMT expressions, and resolves a relative PackageDir against the spec directory.
func LoadSuiteSpec(path string) (*SuiteSpec, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read spec %s: %w", path, err)
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()

	var suite SuiteSpec
	input := struct {
		*SuiteSpec
		Specs []json.RawMessage `json:"specs"`
	}{SuiteSpec: &suite}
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

	if strings.HasPrefix(suite.PackageDir, "${GOROOT}/") || suite.PackageDir == "${GOROOT}" {
		out, err := exec.Command("go", "env", "GOROOT").Output()
		if err != nil {
			return nil, fmt.Errorf("spec %s: go env GOROOT: %w", path, err)
		}
		suite.stdlib = true
		suite.sourceRoot = strings.TrimSpace(string(out))
		if !filepath.IsAbs(suite.sourceRoot) {
			return nil, fmt.Errorf("spec %s: go env GOROOT returned invalid root %q", path, suite.sourceRoot)
		}
		suite.PackageDir = filepath.Join(suite.sourceRoot, strings.TrimPrefix(suite.PackageDir, "${GOROOT}"))
	} else if strings.Contains(suite.PackageDir, "${GNO_DIR}") {
		gnoDir := os.Getenv("GNO_DIR")
		if gnoDir == "" {
			return nil, fmt.Errorf("spec %s references ${GNO_DIR} with empty GNO_DIR", path)
		}
		suite.sourceRoot, err = filepath.Abs(gnoDir)
		if err != nil {
			return nil, err
		}
		suite.PackageDir = strings.ReplaceAll(suite.PackageDir, "${GNO_DIR}", suite.sourceRoot)
	}
	if suite.PackageDir == "" {
		return nil, fmt.Errorf("spec %s: missing package_dir", path)
	}
	if !filepath.IsAbs(suite.PackageDir) {
		suite.PackageDir = filepath.Join(filepath.Dir(path), suite.PackageDir)
	}
	validated, err := suite.Validated()
	if err != nil {
		return nil, fmt.Errorf("validate spec %s: %w", path, err)
	}
	return validated, nil
}

// LoadPackage records source paths relative to the root used by the suite.
func (s *SuiteSpec) LoadPackage() (*TypedPackage, error) {
	return load(s.PackageDir, s.Files, s.sourceRoot, s.stdlib, false)
}

// Load parses and type-checks the listed Go source files inside dir.
func Load(dir string, files []string) (*TypedPackage, error) {
	return load(dir, files, "", false, false)
}

func discoverFiles(dir string) ([]string, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, fmt.Errorf("read package dir %s: %w", dir, err)
	}
	var names []string
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		name := e.Name()
		switch filepath.Ext(name) {
		case ".go":
			if strings.HasSuffix(name, "_test.go") {
				continue
			}
			match, err := build.Default.MatchFile(dir, name)
			if err != nil {
				return nil, err
			}
			if !match {
				continue
			}
		case ".gno":
			if strings.HasSuffix(name, "_test.gno") || strings.HasSuffix(name, "_filetest.gno") {
				continue
			}
		default:
			continue
		}
		names = append(names, name)
	}
	return names, nil
}

func load(dir string, files []string, root string, stdlib, harness bool) (*TypedPackage, error) {
	names := files
	if len(names) == 0 {
		var err error
		names, err = discoverFiles(dir)
		if err != nil {
			return nil, err
		}
	}
	if len(names) == 0 {
		return nil, fmt.Errorf("no package source files in %s", dir)
	}
	if root == "" {
		var err error
		root, err = moduleRoot(dir)
		if err != nil {
			return nil, err
		}
	}

	fset := token.NewFileSet()
	parsed, err := parseSources(fset, root, dir, names)
	if err != nil {
		return nil, err
	}
	info := NewTypeInfo()
	var goRoot string
	if stdlib {
		goRoot = root
	}
	exports, err := importExports(dir, parsed, goRoot, harness)
	if err != nil {
		return nil, err
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "gc", func(path string) (io.ReadCloser, error) {
		entry := exports[path]
		if entry.Error != nil {
			return nil, errors.New(entry.Error.Err)
		}
		return os.Open(entry.Export)
	})}
	sources := map[*types.Package]bool{}
	var dependencies []*ast.File
	var initOrder []*types.Initializer
	if harness {
		gc := conf.Importer
		loaded := map[string]*types.Package{}
		conf.Importer = importFunc(func(path string) (*types.Package, error) {
			if pkg := loaded[path]; pkg != nil {
				return pkg, nil
			}
			entry := exports[path]
			local := entry.sourceIn(root)
			// The gc importer owns a separate package cache. Check consumers of
			// source types with this importer so both paths share named types.
			if !local && !slices.ContainsFunc(entry.Deps, func(dep string) bool {
				return exports[dep].sourceIn(root)
			}) {
				return gc.Import(path)
			}
			if entry.Error != nil {
				return nil, errors.New(entry.Error.Err)
			}
			cfg, facts, base, names := conf, info, root, entry.GoFiles
			if !local {
				cfg.IgnoreFuncBodies = true
				facts, base, names = nil, "", entry.CompiledGoFiles
			}
			files, err := parseSources(fset, base, entry.Dir, names)
			if err != nil {
				return nil, err
			}
			pkg, err := cfg.Check(path, fset, files, facts)
			if err != nil {
				return nil, err
			}
			loaded[path] = pkg
			if local {
				sources[pkg] = true
				dependencies = append(dependencies, files...)
				// go/types overwrites Info.InitOrder on each Check call; accumulate
				// imported source packages in topological import order.
				initOrder = append(initOrder, info.InitOrder...)
			}
			return pkg, nil
		})
	}
	pkg, err := conf.Check(parsed[0].Name.Name, fset, parsed, info)
	if err != nil {
		return nil, fmt.Errorf("type-check %s: %w", dir, err)
	}
	if len(initOrder) > 0 {
		info.InitOrder = append(initOrder, info.InitOrder...)
	}
	sources[pkg] = true
	return &TypedPackage{Sources: sources, Fset: fset, Files: append(parsed, dependencies...), Pkg: pkg, Info: info}, nil
}

type importFunc func(string) (*types.Package, error)

func (f importFunc) Import(path string) (*types.Package, error) { return f(path) }

func parseSources(fset *token.FileSet, root, dir string, names []string) ([]*ast.File, error) {
	parsed := make([]*ast.File, 0, len(names))
	for _, name := range names {
		diskPath := name
		if !filepath.IsAbs(name) {
			diskPath = filepath.Join(dir, name)
		}
		displayPath := diskPath
		if root != "" {
			var err error
			displayPath, err = sourceRelPath(root, diskPath)
			if err != nil {
				return nil, err
			}
		}
		src, err := os.ReadFile(diskPath)
		if err != nil {
			return nil, fmt.Errorf("read source %s: %w", diskPath, err)
		}
		af, err := parser.ParseFile(fset, displayPath, src, 0)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", displayPath, err)
		}
		parsed = append(parsed, af)
	}

	return parsed, nil
}

// NewTypeInfo collects the facts required by selection and lowering.
func NewTypeInfo() *types.Info {
	return &types.Info{
		Instances:  make(map[*ast.Ident]types.Instance),
		Scopes:     make(map[ast.Node]*types.Scope),
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Implicits:  make(map[ast.Node]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
}

type exportInfo struct {
	Module                                   *struct{ Dir string }
	Dir                                      string
	GoFiles, CgoFiles, CompiledGoFiles, Deps []string
	ImportPath                               string
	Export                                   string
	Error                                    *struct{ Err string }
}

func (e exportInfo) sourceIn(root string) bool {
	return e.Module != nil && e.Module.Dir == root && len(e.CgoFiles) == 0 && e.ImportPath != "github.com/notJoon/tminus/tm"
}

// go list reports module-version errors on stderr, but -e may put a compiler
// mismatch in a package's JSON Error even when the command succeeds.
var (
	moduleVersionError   = regexp.MustCompile(`requires go >= ([^[:space:]]+) \(running go ([^; )]+)`)
	compilerVersionError = regexp.MustCompile(`(?m)^compile: version "([^"\n]+)" does not match go tool version "([^"\n]+)"`)
)

func exportToolchainError(message string) error {
	if m := moduleVersionError.FindStringSubmatch(message); m != nil {
		return fmt.Errorf("Go export data requires Go >= %s, found Go %s: select a compatible go on PATH (export loading uses GOTOOLCHAIN=local)", m[1], m[2])
	}
	if m := compilerVersionError.FindStringSubmatch(message); m != nil {
		return fmt.Errorf("Go export data: compiler %s does not match go tool %s: unset a stale GOROOT or align it with the go on PATH (export loading uses GOTOOLCHAIN=local)", m[1], m[2])
	}
	return nil
}

func importExports(dir string, files []*ast.File, goRoot string, harness bool) (map[string]exportInfo, error) {
	var paths []string
	for _, file := range files {
		for _, imp := range file.Imports {
			path, err := strconv.Unquote(imp.Path.Value)
			if err != nil {
				return nil, err
			}
			if path != "unsafe" && path != "C" {
				paths = append(paths, path)
			}
		}
	}
	if len(paths) == 0 {
		return nil, nil
	}
	slices.Sort(paths)
	paths = slices.Compact(paths)
	mod := "-mod=readonly"
	goBin := "go"
	if goRoot != "" {
		mod = "-mod=vendor"
		goBin = filepath.Join(goRoot, "bin", "go")
	}
	args := []string{"list", mod, "-e", "-export"}
	if harness {
		args = append(args, "-deps", "-compiled", "-json=ImportPath,Export,Error,Module,Dir,GoFiles,CgoFiles,CompiledGoFiles,Deps")
	} else {
		args = append(args, "-json=ImportPath,Export,Error")
	}
	args = append(append(args, "--"), paths...)
	cmd := exec.Command(goBin, args...)
	cmd.Dir = dir
	// Keep go list's PWD consistent with the module path even through symlinks.
	cmd.Env = append(cmd.Environ(), "GOPROXY=off", "GONOPROXY=none", "GOSUMDB=off", "GOTOOLCHAIN=local")
	if goRoot != "" {
		cmd.Env = append(cmd.Env, "GOROOT="+goRoot)
	}
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if mismatch := exportToolchainError(stderr.String()); mismatch != nil {
		return nil, mismatch
	}
	if err != nil {
		return nil, fmt.Errorf("go list %s: %w: %s", strings.Join(paths, " "), err, strings.TrimSpace(stderr.String()))
	}
	exports := map[string]exportInfo{}
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var entry exportInfo
		if err := dec.Decode(&entry); err != nil {
			return nil, err
		}
		if entry.Error != nil {
			if mismatch := exportToolchainError(entry.Error.Err); mismatch != nil {
				return nil, mismatch
			}
		}
		exports[entry.ImportPath] = entry
	}
	return exports, nil
}

func moduleRoot(dir string) (string, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return "", fmt.Errorf("resolve package dir %s: %w", dir, err)
	}
	for d := abs; ; d = filepath.Dir(d) {
		if _, err := os.Stat(filepath.Join(d, "go.mod")); err == nil {
			return d, nil
		}
		if filepath.Dir(d) == d {
			return "", fmt.Errorf("package dir %s is not inside a Go module", dir)
		}
	}
}

func sourceRelPath(root, path string) (string, error) {
	abs, err := filepath.Abs(path)
	if err != nil {
		return "", fmt.Errorf("resolve source %s: %w", path, err)
	}
	rel, err := filepath.Rel(root, abs)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("source %s is outside the source root", path)
	}
	return filepath.ToSlash(rel), nil
}
