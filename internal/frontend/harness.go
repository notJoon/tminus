package frontend

import (
	"encoding/json"
	"fmt"
	"go/ast"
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

// LoadProduction loads only the production Go files selected by the active build.
func LoadProduction(dir string) (*TypedPackage, error) {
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
	return Load(dir, files.GoFiles)
}

// LoadHarnesses uses the Go command's active build configuration to select
// production and same-package harness files. Ordinary tests are independent.
func LoadHarnesses(dir, only string) (*TypedPackage, []*ast.FuncDecl, error) {
	files, err := listPackageFiles(dir)
	if err != nil {
		return nil, nil, err
	}
	if len(files.CgoFiles) > 0 {
		return nil, nil, fmt.Errorf("cgo package %s is unsupported", dir)
	}
	names := files.GoFiles
	for _, name := range files.TestGoFiles {
		if strings.HasSuffix(name, "_tminus_test.go") {
			names = append(names, name)
		}
	}
	if len(names) == len(files.GoFiles) {
		return nil, nil, fmt.Errorf("no same-package *_tminus_test.go files in %s", dir)
	}
	pkg, err := Load(dir, names)
	if err != nil {
		return nil, nil, err
	}
	var roots []*ast.FuncDecl
	for _, file := range pkg.Files[len(files.GoFiles):] {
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
	if len(roots) == 0 {
		return nil, nil, fmt.Errorf("no VerifyXxx harness matched %q in %s", only, dir)
	}
	return pkg, roots, nil
}
