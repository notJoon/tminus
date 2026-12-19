// Package frontend parses and type-checks Go/Gno sources into a Package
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
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/notJoon/tminus/internal/spec"
)

// Package is the frontend output and owns the unified go/types.Info across
// Pkg and every source-loaded dependency in Sources (including dependency-ordered
// InitOrder). AST nodes and types.Info keys stay inside this Go process and never
// cross the IR boundary.
type Package struct {
	// Initializers in these non-standard imports cross an opaque package boundary.
	AssumedInits []string
	Sources      map[*types.Package]bool
	Fset         *token.FileSet
	Files        []*ast.File // root package files first, then dependency files in import order
	rootFiles    int         // number of root package files at the start of Files
	Pkg          *types.Package
	Info         *types.Info // Defs, Uses, Types, Selections, Instances and InitOrder drive lowering
}

// FuncName returns the package-local function name or receiver-qualified method name (e.g. "T.M").
func FuncName(f *types.Func) string {
	sig := f.Type().(*types.Signature)
	if sig.Recv() == nil {
		return f.Name()
	}
	recv := sig.Recv().Type()
	if ptr, ok := recv.(*types.Pointer); ok {
		recv = ptr.Elem()
	}
	return types.TypeString(recv, func(*types.Package) string { return "" }) + "." + f.Name()
}

// Funcs returns every function and method declared in the root package, in file and declaration order.
func (pkg *Package) Funcs() []*types.Func {
	var out []*types.Func
	for _, file := range pkg.Files[:pkg.rootFiles] {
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
func (pkg *Package) ExportedFuncs() []*types.Func {
	var out []*types.Func
	for _, f := range pkg.Funcs() {
		// FuncName is receiver-qualified for methods, so IsExported checks receiver visibility too.
		if f.Exported() && ast.IsExported(FuncName(f)) {
			out = append(out, f)
		}
	}
	return out
}

// DeclPos returns the position of the func keyword declaring f in the root
// package, without adjusting for line directives.
func (pkg *Package) DeclPos(f *types.Func) token.Position {
	for _, file := range pkg.Files[:pkg.rootFiles] {
		if f.Pos() < file.FileStart || f.Pos() > file.FileEnd {
			continue
		}
		for _, decl := range file.Decls {
			if fd, ok := decl.(*ast.FuncDecl); ok && fd.Name.Pos() == f.Pos() {
				return pkg.Fset.PositionFor(fd.Pos(), false)
			}
		}
	}
	return pkg.Fset.PositionFor(f.Pos(), false)
}

type loadConfig struct {
	dir           string
	files         []string
	root          string
	stdlib        bool
	sourceImports bool
}

// LoadSuite parses and type-checks the package targeted by s, recording source
// paths relative to s.SourceRoot() when set. Invokes `go list` for imports.
func LoadSuite(s *spec.Suite) (*Package, error) {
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
func Load(dir string, files []string) (*Package, error) {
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

func load(cfg loadConfig) (*Package, error) {
	names, root, goRoot, err := resolveLoadInputs(cfg)
	if err != nil {
		return nil, err
	}

	fset := token.NewFileSet()
	parsed, err := parseSources(fset, root, cfg.dir, names)
	if err != nil {
		return nil, err
	}

	exports, err := importExports(cfg.dir, parsed, goRoot, cfg.sourceImports)
	if err != nil {
		return nil, err
	}

	info := NewTypeInfo()
	sources := map[*types.Package]bool{}
	conf := types.Config{Importer: gcImporter(fset, exports)}
	var loader *sourceImporter
	if cfg.sourceImports {
		loader = &sourceImporter{
			fset:         fset,
			root:         root,
			exports:      exports,
			gc:           conf.Importer,
			info:         info,
			sources:      sources,
			loaded:       map[string]*types.Package{},
			initializers: map[string][]*types.Initializer{},
		}
		conf.Importer = loader
	}

	pkg, err := conf.Check(parsed[0].Name.Name, fset, parsed, info)
	if err != nil {
		return nil, fmt.Errorf("type-check %s: %w", cfg.dir, err)
	}
	var dependencies []*ast.File
	if loader != nil {
		dependencies = loader.dependencies
		ordered, err := loader.orderedInitializers()
		if err != nil {
			return nil, err
		}
		info.InitOrder = append(ordered, info.InitOrder...)
	}
	var assumed []string
	for path, entry := range exports {
		if !entry.Standard && path != "github.com/notJoon/tminus/tm" && (loader == nil || !sources[loader.loaded[path]]) && entry.mayInitialize() {
			assumed = append(assumed, path)
		}
	}
	slices.Sort(assumed)
	sources[pkg] = true
	return &Package{
		AssumedInits: assumed,
		Sources:      sources,
		Fset:         fset,
		Files:        append(parsed, dependencies...),
		rootFiles:    len(parsed),
		Pkg:          pkg,
		Info:         info,
	}, nil
}

func resolveLoadInputs(cfg loadConfig) (names []string, root, goRoot string, err error) {
	names = cfg.files
	if len(names) == 0 {
		names, err = discoverFiles(cfg.dir)
		if err != nil {
			return nil, "", "", err
		}
	}
	if len(names) == 0 {
		return nil, "", "", fmt.Errorf("no package source files in %s", cfg.dir)
	}
	root = cfg.root
	if cfg.stdlib {
		goRoot = root
	} else if gr := stdlibRoot(cfg.dir); gr != "" {
		goRoot = gr
		if root == "" {
			root = gr
		}
	}
	if root == "" {
		root, err = moduleRoot(cfg.dir)
		if err != nil {
			return nil, "", "", err
		}
	}
	return names, root, goRoot, nil
}

func stdlibRoot(dir string) string {
	cmd := exec.Command("go", "env", "GOROOT")
	cmd.Env = append(cmd.Environ(), offlineGoEnv...)
	out, err := cmd.Output()
	if err != nil {
		return ""
	}
	goRoot := strings.TrimSpace(string(out))
	if goRoot == "" || !filepath.IsAbs(goRoot) {
		return ""
	}
	realRoot, err := filepath.EvalSymlinks(goRoot)
	if err != nil {
		return ""
	}
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return ""
	}
	realDir, err := filepath.EvalSymlinks(absDir)
	if err != nil {
		return ""
	}
	realSrc := filepath.Join(realRoot, "src")
	rel, err := filepath.Rel(realSrc, realDir)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return ""
	}
	return realRoot
}

func gcImporter(fset *token.FileSet, exports map[string]exportInfo) types.Importer {
	return importer.ForCompiler(fset, "gc", func(path string) (io.ReadCloser, error) {
		entry, ok := exports[path]
		if !ok {
			return nil, fmt.Errorf("no export data for %s", path)
		}
		if entry.Error != nil {
			return nil, errors.New(entry.Error.Err)
		}
		if entry.Export == "" {
			return nil, fmt.Errorf("no export data for %s", path)
		}
		return os.Open(entry.Export)
	})
}

type sourceImporter struct {
	fset         *token.FileSet
	root         string
	exports      map[string]exportInfo
	gc           types.Importer
	info         *types.Info
	sources      map[*types.Package]bool
	loaded       map[string]*types.Package
	dependencies []*ast.File
	initializers map[string][]*types.Initializer
}

func (h *sourceImporter) Import(path string) (*types.Package, error) {
	if pkg := h.loaded[path]; pkg != nil {
		return pkg, nil
	}
	entry := h.exports[path]
	local := entry.sourceIn(h.root)
	// The gc importer owns a separate package cache. Check consumers of
	// source types with this importer so both paths share named types.
	if !local && !slices.ContainsFunc(entry.Deps, func(dep string) bool {
		return h.exports[dep].sourceIn(h.root)
	}) {
		return h.gc.Import(path)
	}
	if entry.Error != nil {
		return nil, errors.New(entry.Error.Err)
	}

	conf := types.Config{Importer: h}
	facts, base, names := h.info, h.root, entry.GoFiles
	if !local {
		conf.IgnoreFuncBodies = true
		facts, base, names = nil, "", entry.CompiledGoFiles
	}
	files, err := parseSources(h.fset, base, entry.Dir, names)
	if err != nil {
		return nil, err
	}
	pkg, err := conf.Check(path, h.fset, files, facts)
	if err != nil {
		return nil, err
	}
	h.loaded[path] = pkg
	if local {
		h.sources[pkg] = true
		h.dependencies = append(h.dependencies, files...)
		// Each go/types Check replaces Info.InitOrder. Keep this package's order until linking.
		if len(h.info.InitOrder) != 0 {
			h.initializers[path] = slices.Clone(h.info.InitOrder)
		}
	}
	return pkg, nil
}

// Go initializes the lexically first package whose imports have finished.
// go/types checks sibling imports in source order, which can be different.
func (h *sourceImporter) orderedInitializers() ([]*types.Initializer, error) {
	if len(h.initializers) <= 1 {
		for _, order := range h.initializers {
			return order, nil
		}
		return nil, nil
	}
	pending := slices.Sorted(maps.Keys(h.exports))
	done := map[string]bool{}
	var result []*types.Initializer
	for len(pending) > 0 {
		i := slices.IndexFunc(pending, func(path string) bool {
			for _, dep := range h.exports[path].Imports {
				if _, listed := h.exports[dep]; listed && !done[dep] {
					return false
				}
			}
			return true
		})
		if i < 0 {
			return nil, fmt.Errorf("cycle ordering package initializers: %v", pending)
		}
		path := pending[i]
		result = append(result, h.initializers[path]...)
		done[path] = true
		pending = slices.Delete(pending, i, i+1)
	}
	return result, nil
}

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
	Module                                            *struct{ Dir string }
	Dir                                               string
	GoFiles, CgoFiles, CompiledGoFiles, Imports, Deps []string
	Standard                                          bool
	ImportPath                                        string
	Export                                            string
	Error                                             *struct{ Err string }
}

// Export data has no initializer bodies. A package with only types, constants
// and functions and no init declaration contributes no startup action.
func (e exportInfo) mayInitialize() bool {
	if len(e.CgoFiles) > 0 || len(e.GoFiles) == 0 {
		return true
	}
	for _, name := range e.GoFiles {
		file, err := parser.ParseFile(token.NewFileSet(), filepath.Join(e.Dir, name), nil, parser.SkipObjectResolution)
		if err != nil {
			return true
		}
		for _, d := range file.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				if d.Recv == nil && d.Name.Name == "init" {
					return true
				}
			case *ast.GenDecl:
				if d.Tok == token.VAR {
					for _, sp := range d.Specs {
						if len(sp.(*ast.ValueSpec).Values) != 0 {
							return true
						}
					}
				}
			}
		}
	}
	return false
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

func importExports(dir string, files []*ast.File, goRoot string, sourceImports bool) (map[string]exportInfo, error) {
	paths, err := collectImportPaths(files)
	if err != nil || len(paths) == 0 {
		return nil, err
	}

	mod := "-mod=readonly"
	if goRoot != "" {
		mod = "-mod=vendor"
	}
	args := []string{"list", mod, "-e", "-export", "-deps"}
	jsonFlag := "-json=ImportPath,Export,Error,Standard,Dir,GoFiles,CgoFiles"
	if sourceImports {
		args = append(args, "-compiled")
		jsonFlag += ",Module,CompiledGoFiles,Imports,Deps"
	}
	args = append(args, jsonFlag, "--")
	args = append(args, paths...)

	cmd := exec.Command("go", args...)
	cmd.Dir = dir
	// Keep go list's PWD consistent with the module path even through symlinks.
	cmd.Env = append(cmd.Environ(), offlineGoEnv...)
	if goRoot != "" {
		cmd.Env = append(cmd.Env, "GOROOT="+goRoot, "GOWORK=off")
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
	return decodeExports(out)
}

func collectImportPaths(files []*ast.File) ([]string, error) {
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
	slices.Sort(paths)
	return slices.Compact(paths), nil
}

func decodeExports(out []byte) (map[string]exportInfo, error) {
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
	root, err = filepath.EvalSymlinks(root)
	if err != nil {
		return "", err
	}
	abs, err = filepath.EvalSymlinks(abs)
	if err != nil {
		return "", err
	}
	rel, err := filepath.Rel(root, abs)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) {
		return "", fmt.Errorf("source %s is outside the source root", path)
	}
	return filepath.ToSlash(rel), nil
}
