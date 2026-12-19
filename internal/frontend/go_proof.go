package frontend

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/types"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

type packageFiles struct {
	GoFiles, CgoFiles, TestGoFiles, IgnoredGoFiles []string
	Error                                          *struct{ Err string }
}

// offlineGoEnv keeps go commands from downloading modules or toolchains.
var offlineGoEnv = []string{"GOPROXY=off", "GONOPROXY=none", "GOSUMDB=off", "GOTOOLCHAIN=local"}

func listPackageFiles(dir string) (*packageFiles, error) {
	goRoot := stdlibRoot(dir)
	mod, goBin := "-mod=readonly", "go"
	if goRoot != "" {
		mod = "-mod=vendor"
		goBin = filepath.Join(goRoot, "bin", "go")
	}
	cmd := exec.Command(goBin, "list", mod, "-e", "-json=GoFiles,CgoFiles,TestGoFiles,IgnoredGoFiles,Error", ".")
	cmd.Dir = dir
	cmd.Env = append(cmd.Environ(), offlineGoEnv...)
	if goRoot != "" {
		cmd.Env = append(cmd.Env, "GOROOT="+goRoot, "GOWORK=off")
	}
	out, err := cmd.Output()
	if err != nil {
		if exit, ok := err.(*exec.ExitError); ok {
			return nil, fmt.Errorf("go list %s: %w: %s", dir, err, exit.Stderr)
		}
		return nil, err
	}
	var files packageFiles
	if err := json.Unmarshal(out, &files); err != nil {
		return nil, err
	}
	if files.Error != nil && !(len(files.IgnoredGoFiles) > 0 && strings.Contains(files.Error.Err, "build constraints exclude all Go files")) {
		return nil, fmt.Errorf("go list %s: %s", dir, files.Error.Err)
	}
	return &files, nil
}

// lowerableFiles lists the active package files tminus can type-check.
func lowerableFiles(dir string) (*packageFiles, error) {
	files, err := listPackageFiles(dir)
	if err != nil {
		return nil, err
	}
	if len(files.CgoFiles) > 0 {
		return nil, fmt.Errorf("cgo package %s is unsupported", dir)
	}
	if len(files.GoFiles) == 0 {
		return nil, fmt.Errorf("no production Go files in %s", dir)
	}
	return files, nil
}

func isHarnessFile(name string) bool {
	return strings.HasSuffix(name, "_tminus_test.go")
}

// LoadProduction loads only the production Go files selected by the active build.
// Invokes `go list` to discover active build files and import export data.
func LoadProduction(dir string) (*Package, error) {
	files, err := lowerableFiles(dir)
	if err != nil {
		return nil, err
	}
	return Load(dir, files.GoFiles)
}

// LoadCoverage shares one type check between the package-only and Go harness
// views of the same production declarations. Invokes `go list`.
func LoadCoverage(dir string) (production, harness *Package, err error) {
	files, err := lowerableFiles(dir)
	if err != nil {
		return nil, nil, err
	}
	harness, err = load(loadConfig{dir: dir, files: files.GoFiles, harness: true})
	if err != nil {
		return nil, nil, err
	}
	local := *harness
	local.Files = harness.Files[:len(files.GoFiles)]
	local.Sources = map[*types.Package]bool{local.Pkg: true}
	return &local, harness, nil
}

// LoadGoProofs uses the Go command's active build configuration (`go list`) to select
// production and same-package Go proof (*_tminus_test.go) files. Ordinary tests are
// independent. A nonempty only keeps the named VerifyXxx function; no match yields no roots.
func LoadGoProofs(dir, only string) (*Package, []*types.Func, error) {
	files, err := lowerableFiles(dir)
	if err != nil {
		return nil, nil, err
	}
	names := slices.Clone(files.GoFiles)
	for _, name := range files.TestGoFiles {
		if isHarnessFile(name) {
			names = append(names, name)
		}
	}
	if len(names) == len(files.GoFiles) {
		return nil, nil, fmt.Errorf("no same-package *_tminus_test.go files in %s", dir)
	}

	pkg, err := load(loadConfig{dir: dir, files: names, harness: true})
	if err != nil {
		return nil, nil, err
	}
	roots := findVerifyRoots(pkg, pkg.Files[len(files.GoFiles):len(names)], only)
	if len(roots) == 0 && only == "" {
		return nil, nil, fmt.Errorf("no VerifyXxx harness in %s", dir)
	}
	return pkg, roots, nil
}

func findVerifyRoots(pkg *Package, files []*ast.File, only string) []*types.Func {
	var roots []*types.Func
	for _, file := range files {
		for _, decl := range file.Decls {
			fd, ok := decl.(*ast.FuncDecl)
			if !ok || fd.Recv != nil {
				continue
			}
			suffix, ok := strings.CutPrefix(fd.Name.Name, "Verify")
			if !ok || suffix == "" {
				continue
			}
			first, _ := utf8.DecodeRuneInString(suffix)
			if unicode.IsLower(first) {
				continue
			}
			if only != "" && only != fd.Name.Name {
				continue
			}
			roots = append(roots, pkg.Info.Defs[fd.Name].(*types.Func))
		}
	}
	return roots
}
