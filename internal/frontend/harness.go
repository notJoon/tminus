package frontend

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/types"
	"os/exec"
	"strings"
	"unicode"
	"unicode/utf8"
)

type packageFiles struct {
	GoFiles, CgoFiles, TestGoFiles, IgnoredGoFiles []string
	Error                                          *struct{ Err string }
}

func listPackageFiles(dir string) (*packageFiles, error) {
	cmd := exec.Command("go", "list", "-mod=readonly", "-e", "-json=GoFiles,CgoFiles,TestGoFiles,IgnoredGoFiles,Error", ".")
	cmd.Dir = dir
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
func LoadProduction(dir string) (*TypedPackage, error) {
	files, err := lowerableFiles(dir)
	if err != nil {
		return nil, err
	}
	return Load(dir, files.GoFiles)
}

// LoadCoverage shares one type check between the package-only and Go harness
// views of the same production declarations.
func LoadCoverage(dir string) (production, harness *TypedPackage, err error) {
	files, err := lowerableFiles(dir)
	if err != nil {
		return nil, nil, err
	}
	harness, err = load(dir, files.GoFiles, "", false, true)
	if err != nil {
		return nil, nil, err
	}
	local := *harness
	local.Files = harness.Files[:len(files.GoFiles)]
	local.Sources = map[*types.Package]bool{local.Pkg: true}
	return &local, harness, nil
}

// LoadHarnesses uses the Go command's active build configuration to select
// production and same-package harness files. Ordinary tests are independent.
// A nonempty only keeps the named harness; no match yields no roots.
func LoadHarnesses(dir, only string) (*TypedPackage, []*ast.FuncDecl, error) {
	files, err := lowerableFiles(dir)
	if err != nil {
		return nil, nil, err
	}
	names := files.GoFiles
	for _, name := range files.TestGoFiles {
		if isHarnessFile(name) {
			names = append(names, name)
		}
	}
	if len(names) == len(files.GoFiles) {
		return nil, nil, fmt.Errorf("no same-package *_tminus_test.go files in %s", dir)
	}
	pkg, err := load(dir, names, "", false, true)
	if err != nil {
		return nil, nil, err
	}
	var roots []*ast.FuncDecl
	for _, file := range pkg.Files[len(files.GoFiles):len(names)] {
		for _, decl := range file.Decls {
			f, ok := decl.(*ast.FuncDecl)
			if !ok || f.Recv != nil {
				continue
			}
			suffix, ok := strings.CutPrefix(f.Name.Name, "Verify")
			first, _ := utf8.DecodeRuneInString(suffix)
			if ok && suffix != "" && !unicode.IsLower(first) && (only == "" || only == f.Name.Name) {
				roots = append(roots, f)
			}
		}
	}
	if len(roots) == 0 && only == "" {
		return nil, nil, fmt.Errorf("no VerifyXxx harness in %s", dir)
	}
	return pkg, roots, nil
}
