package frontend

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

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
	if err := dec.Decode(&suite); err != nil {
		return nil, fmt.Errorf("parse spec %s: %w", path, err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return nil, fmt.Errorf("parse spec %s: trailing JSON content", path)
	}

	if strings.Contains(suite.PackageDir, "${GNO_DIR}") {
		gnoDir := os.Getenv("GNO_DIR")
		if gnoDir == "" {
			return nil, fmt.Errorf("spec %s references ${GNO_DIR} with empty GNO_DIR", path)
		}
		suite.PackageDir = strings.ReplaceAll(suite.PackageDir, "${GNO_DIR}", gnoDir)
	}
	if suite.PackageDir == "" {
		return nil, fmt.Errorf("spec %s: missing package_dir", path)
	}
	if !filepath.IsAbs(suite.PackageDir) {
		suite.PackageDir = filepath.Join(filepath.Dir(path), suite.PackageDir)
	}
	if err := ValidateSuite(&suite); err != nil {
		return nil, fmt.Errorf("validate spec %s: %w", path, err)
	}
	return &suite, nil
}

// Load parses and type-checks the listed Go source files inside dir.
func Load(dir string, files []string) (*TypedPackage, error) {
	names := files
	if len(names) == 0 {
		entries, err := os.ReadDir(dir)
		if err != nil {
			return nil, fmt.Errorf("read package dir %s: %w", dir, err)
		}
		for _, e := range entries {
			name := e.Name()
			if !e.IsDir() && strings.HasSuffix(name, ".go") && !strings.HasSuffix(name, "_test.go") {
				names = append(names, name)
			}
		}
		sort.Strings(names)
	}
	if len(names) == 0 {
		return nil, fmt.Errorf("no Go source files in %s", dir)
	}

	root, err := moduleRoot(dir)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	parsed := make([]*ast.File, 0, len(names))
	for _, name := range names {
		diskPath := name
		if !filepath.IsAbs(name) {
			diskPath = filepath.Join(dir, name)
		}
		displayPath, err := moduleRelPath(root, diskPath)
		if err != nil {
			return nil, err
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

	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
	}
	var conf types.Config
	pkg, err := conf.Check(parsed[0].Name.Name, fset, parsed, info)
	if err != nil {
		return nil, fmt.Errorf("type-check %s: %w", dir, err)
	}
	if pkg == nil {
		return nil, errors.New("type-check returned nil package")
	}
	return &TypedPackage{
		Fset:  fset,
		Files: parsed,
		Pkg:   pkg,
		Info:  info,
	}, nil
}

// moduleRoot returns the nearest directory at or above dir that holds go.mod.
// TODO: .gno packages under ${GNO_DIR} have gnomod.toml and no go.mod here.
// Record paths against an explicit root in the IR file table instead.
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

// moduleRelPath names a source file relative to the module root, so recorded
// paths do not depend on the working directory and never hold absolute paths.
func moduleRelPath(root, path string) (string, error) {
	abs, err := filepath.Abs(path)
	if err != nil {
		return "", fmt.Errorf("resolve source %s: %w", path, err)
	}
	rel, err := filepath.Rel(root, abs)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("source %s is outside the Go module", path)
	}
	return filepath.ToSlash(rel), nil
}
