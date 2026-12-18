// Package frontend parses and type-checks Go/Gno sources into a TypedPackage
// using go/parser, go/types, and `go list` (with GOTOOLCHAIN=local and GOPROXY=off).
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

	"github.com/notJoon/tminus/internal/spec"
)

// TypedPackage is the frontend output and owns the unified go/types.Info across
// Pkg and every source-loaded dependency in Sources (including dependency-ordered
// InitOrder). AST nodes and types.Info keys stay inside this Go process and never
// cross the IR boundary.
type TypedPackage struct {
	Sources   map[*types.Package]bool
	Fset      *token.FileSet
	Files     []*ast.File // root package files first, then dependency files in import order
	rootFiles int         // number of root package files at the start of Files
	Pkg       *types.Package
	Info      *types.Info // Defs, Uses, Types, Selections, Instances and InitOrder drive lowering
}

// FuncName returns the package-local function name or receiver-qualified method name (e.g. "T.M").
func FuncName(f *types.Func) string {
	if f == nil {
		return ""
	}
	sig, ok := f.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return f.Name()
	}
	recv := sig.Recv().Type()
	if ptr, ok := recv.(*types.Pointer); ok {
		recv = ptr.Elem()
	}
	return types.TypeString(recv, func(*types.Package) string { return "" }) + "." + f.Name()
}

// Funcs returns every function and method declared in the root package, in file and declaration order.
func (pkg *TypedPackage) Funcs() []*types.Func {
	if pkg == nil {
		return nil
	}
	n := pkg.rootFiles
	if n == 0 || n > len(pkg.Files) {
		n = len(pkg.Files)
	}
	var out []*types.Func
	for _, file := range pkg.Files[:n] {
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			if f, ok := pkg.Info.Defs[fd.Name].(*types.Func); ok {
				out = append(out, f)
			}
		}
	}
	return out
}

// ExportedFuncs returns exported functions and exported methods of exported receiver types
// declared in the root package, in file and declaration order.
func (pkg *TypedPackage) ExportedFuncs() []*types.Func {
	var out []*types.Func
	for _, f := range pkg.Funcs() {
		// FuncName is receiver-qualified for methods, so IsExported checks receiver visibility too.
		if f.Exported() && ast.IsExported(FuncName(f)) {
			out = append(out, f)
		}
	}
	return out
}

// PosOf returns the source position of obj in pkg's FileSet without adjusting for line directives.
func (pkg *TypedPackage) PosOf(obj types.Object) token.Position {
	if pkg == nil || pkg.Fset == nil || obj == nil {
		return token.Position{}
	}
	return pkg.Fset.PositionFor(obj.Pos(), false)
}

type loadConfig struct {
	dir     string
	files   []string
	root    string
	stdlib  bool
	harness bool
}

// LoadSuite parses and type-checks the package targeted by s, recording source
// paths relative to s.SourceRoot() when set. Invokes `go list` for imports.
func LoadSuite(s *spec.Suite) (*TypedPackage, error) {
	if s == nil {
		return nil, errors.New("nil Suite")
	}
	return load(loadConfig{
		dir:    s.PackageDir,
		files:  s.Files,
		root:   s.SourceRoot(),
		stdlib: s.IsStdlib(),
	})
}

// Load parses and type-checks the listed Go/Gno source files inside dir.
// If files is empty, non-test Go/Gno files in dir are discovered automatically.
// Invokes `go list` to load export data for imports.
func Load(dir string, files []string) (*TypedPackage, error) {
	return load(loadConfig{dir: dir, files: files})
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

func load(cfg loadConfig) (*TypedPackage, error) {
	dir, names, root, stdlib, harness := cfg.dir, cfg.files, cfg.root, cfg.stdlib, cfg.harness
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
	return &TypedPackage{Sources: sources, Fset: fset, Files: append(parsed, dependencies...), rootFiles: len(parsed), Pkg: pkg, Info: info}, nil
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
