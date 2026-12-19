package frontend

import (
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/spec"
)

func TestLoadProductionStdlibAndInternalImports(t *testing.T) {
	out, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	goRoot := strings.TrimSpace(string(out))
	link := filepath.Join(t.TempDir(), "hex")
	if err := os.Symlink(filepath.Join(goRoot, "src", "encoding", "hex"), link); err != nil {
		t.Fatal(err)
	}
	pkg, err := LoadProduction(link)
	if err != nil {
		t.Fatal(err)
	}
	if path := pkg.Fset.File(pkg.Files[0].Pos()).Name(); !strings.HasPrefix(path, "src/encoding/hex/") {
		t.Fatalf("symlinked package source path %q", path)
	}
	for _, rel := range []string{"encoding/hex", "strconv", "net/http"} {
		t.Run(rel, func(t *testing.T) {
			pkg, err := LoadProduction(filepath.Join(goRoot, "src", rel))
			if err != nil {
				t.Fatalf("LoadProduction(%s): %v", rel, err)
			}
			got := pkg.Fset.File(pkg.Files[0].Pos()).Name()
			wantPrefix := "src/" + rel + "/"
			if !strings.HasPrefix(got, wantPrefix) {
				t.Fatalf("unexpected source path %q, want prefix %q", got, wantPrefix)
			}
		})
	}
}

func TestStdlibRootDoesNotExecuteRepoBinary(t *testing.T) {
	dir := t.TempDir()
	marker := filepath.Join(dir, "executed")
	fakeBinDir := filepath.Join(dir, "bin")
	pkgDir := filepath.Join(dir, "src", "fake")
	if err := os.MkdirAll(fakeBinDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "src", "go.mod"), []byte("module std\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "fake.go"), []byte("package fake\nfunc F() {}\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	script := "#!/bin/sh\ntouch " + marker + "\nexit 99\n"
	if err := os.WriteFile(filepath.Join(fakeBinDir, "go"), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	if got := stdlibRoot(pkgDir); got != "" {
		t.Fatalf("stdlibRoot(%s) = %q, want empty for untrusted repo", pkgDir, got)
	}
	if _, err := LoadProduction(pkgDir); err != nil {
		t.Fatalf("LoadProduction(%s): %v", pkgDir, err)
	}
	if _, err := os.Stat(marker); err == nil {
		t.Fatalf("untrusted repo binary %s was executed", filepath.Join(fakeBinDir, "go"))
	}
}

func TestStandardLibraryPackageDir(t *testing.T) {
	t.Setenv("GNO_DIR", "")
	path := filepath.Join(t.TempDir(), "stdlib.spec.json")
	if err := os.WriteFile(path, []byte(`{"package_dir":"${GOROOT}/src/unicode/utf16","specs":[{"id":"valid","postconditions":["true"]}]}`), 0644); err != nil {
		t.Fatal(err)
	}
	suite, err := spec.Load(path)
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := LoadSuite(suite)
	if err != nil {
		t.Fatal(err)
	}
	if got := pkg.Fset.File(pkg.Files[0].Pos()).Name(); !strings.HasPrefix(got, "src/unicode/utf16/") {
		t.Fatalf("unexpected source path %q", got)
	}
}

func TestLoadRecordsModuleRelativePaths(t *testing.T) {
	rel := filepath.Join("..", "..", "testdata", "exchange")
	abs, err := filepath.Abs(rel)
	if err != nil {
		t.Fatal(err)
	}
	for _, dir := range []string{rel, abs} {
		pkg, err := Load(dir, []string{"exchange.go"})
		if err != nil {
			t.Fatalf("Load(%s): %v", dir, err)
		}
		if got := pkg.Fset.File(pkg.Files[0].Pos()).Name(); got != "testdata/exchange/exchange.go" {
			t.Errorf("Load(%s) recorded %q, want module relative path", dir, got)
		}
	}
}

func TestLoadRejectsSourcesOutsideModule(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "x.go"), []byte("package x\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := Load(dir, []string{"x.go"}); err == nil || !strings.Contains(err.Error(), "not inside a Go module") {
		t.Fatalf("unexpected module error: %v", err)
	}
}

func TestLoadImportErrors(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, tc := range []struct {
		name, goVersion, importPath, goFlags string
		singleLine                           bool
		want                                 []string
	}{
		{
			name: "missing import", goVersion: "1.25", importPath: "chain/runtime",
			want: []string{"bad.gno:2:10", "chain/runtime"},
		},
		{
			name: "module requires newer Go", singleLine: true, goVersion: "1.999.0", importPath: "fmt",
			want: []string{"requires Go >= 1.999.0, found Go ", "PATH", "GOTOOLCHAIN=local"},
		},
		{
			name: "compiler version mismatch", singleLine: true, goVersion: "1.25", importPath: "fmt",
			// Exercise go list -e's JSON Error with a single installed toolchain.
			goFlags: "-gcflags=fmt=-goversion=go1.999.0",
			want:    []string{"compiler go", "does not match go tool go1.999.0", "GOROOT", "GOTOOLCHAIN=local"},
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Setenv("GOFLAGS", tc.goFlags)
			dir := t.TempDir()
			for name, src := range map[string]string{
				"go.mod":  "module example.org/local\n\ngo " + tc.goVersion + "\n",
				"bad.gno": "package bad\nimport _ \"" + tc.importPath + "\"\n",
			} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
					t.Fatal(err)
				}
			}
			_, err := Load(dir, nil)
			if err == nil {
				t.Fatal("Load succeeded")
			}
			for _, want := range tc.want {
				if !strings.Contains(err.Error(), want) {
					t.Errorf("Load: got %q, want %q", err, want)
				}
			}
			if tc.singleLine && strings.ContainsAny(err.Error(), "\r\n") {
				t.Errorf("expected a single-line toolchain diagnostic, got %q", err)
			}
		})
	}
}

func TestHarnessSharesSourceTypesWithExternalImports(t *testing.T) {
	dir := t.TempDir()
	for name, src := range map[string]string{
		"go.mod":               "module example.org/sample\ngo 1.27.0\nrequire example.org/consumer v0.0.0\nreplace example.org/consumer => ./consumer\n",
		"domain/id.go":         "package domain\ntype ID int",
		"consumer/go.mod":      "module example.org/consumer\ngo 1.27.0\n",
		"consumer/consumer.go": "package consumer\nimport \"example.org/sample/domain\"\nfunc Accept(id domain.ID) {}",
		"sample.go": `package sample
import "example.org/consumer"
import "example.org/sample/domain"
func use(id domain.ID) { consumer.Accept(id) }`,
		"sample_tminus_test.go": "package sample\nfunc VerifyOther() {}",
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
	}
	pkg, _, err := LoadGoProofs(dir, "VerifyOther")
	if err != nil {
		t.Fatal(err)
	}
	typ := pkg.Pkg.Scope().Lookup("use").Type().(*types.Signature).Params().At(0).Type()
	if !pkg.Sources[typ.(*types.Named).Obj().Pkg()] || len(pkg.Sources) != 2 {
		t.Fatalf("expected only sample and domain source bodies, got %v", pkg.Sources)
	}
}

func TestProductionInitializerOrderAcrossImports(t *testing.T) {
	dir := t.TempDir()
	for name, src := range map[string]string{
		"go.mod":  "module example.org/order\n\ngo 1.27.0\n",
		"a/a.go":  "package a\nvar A=1",
		"z/z.go":  "package z\nvar Z=2",
		"root.go": "package root\nimport _ \"example.org/order/z\"\nimport _ \"example.org/order/a\"\nvar Root=0",
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0644); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := LoadProduction(dir)
	if err != nil {
		t.Fatal(err)
	}
	var order []string
	for _, init := range pkg.Info.InitOrder {
		order = append(order, init.Lhs[0].Name())
	}
	if got := strings.Join(order, ","); got != "A,Z,Root" {
		t.Fatalf("initializer order %s", got)
	}
}
