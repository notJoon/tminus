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

// LoadSuiteSpec reads a .spec.json file with strict field checking and resolves
// a relative PackageDir against the spec file directory.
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

	fset := token.NewFileSet()
	parsed := make([]*ast.File, 0, len(names))
	for _, name := range names {
		diskPath := name
		displayPath := filepath.Base(name)
		if !filepath.IsAbs(name) {
			diskPath = filepath.Join(dir, name)
			displayPath = filepath.ToSlash(filepath.Clean(name))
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
