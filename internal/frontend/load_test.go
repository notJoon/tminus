package frontend

import (
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLoadSuiteSpecRejectsInvalidSuites(t *testing.T) {
	cases := []struct {
		name string
		json string
		want string
	}{
		{
			name: "repeated_cases",
			json: `{"package_dir":".","specs":[{"cases":[{"id":"lost","postconditions":["false"]}],"cases":[{"id":"kept","postconditions":["true"]}]}]}`,
			want: "specs[0]: duplicate cases",
		},
		{
			name: "missing_grouped_id",
			json: `{"package_dir":".","specs":[{"cases":[{"id":"first"},{}]},{"id":"last"}]}`,
			want: "specs[0].cases[1]: missing id",
		},
		{
			name: "duplicate_id_after_group",
			json: `{"package_dir":".","specs":[{"cases":[{"id":"first"},{"id":"second"}]},{"id":" first "}]}`,
			want: `specs[1]: duplicate spec id "first"`,
		},
		{
			name: "override_shared_steps",
			json: `{"package_dir":".","specs":[{"steps":[],"cases":[{"id":"child","steps":null}]}]}`,
			want: `case "child" cannot override decls or steps`,
		},
		{
			name: "group_preconditions",
			json: `{"package_dir":".","specs":[{"preconditions":["false"],"cases":[{"id":"child"}]}]}`,
			want: `unknown field "preconditions"`,
		},
		{
			name: "unknown_field",
			json: `{"package_dir":".","unknown_key":1}`,
			want: `unknown field "unknown_key"`,
		},
		{
			name: "empty_specs",
			json: `{"package_dir":".","specs":[]}`,
			want: "suite specs must not be empty",
		},
		{
			name: "unbalanced_open_paren",
			json: `{"package_dir":".","specs":[{"id":"Bad_open","preconditions":["(= x 1"],"postconditions":["true"]}]}`,
			want: "Bad_open preconditions[0]: unbalanced",
		},
		{
			name: "unbalanced_close_paren",
			json: `{"package_dir":".","specs":[{"id":"Bad_close","postconditions":["(= x 1))"]}]}`,
			want: "Bad_close postconditions[0]: unbalanced closing",
		},
		{
			name: "multiple_predicate_forms",
			json: `{"package_dir":".","specs":[{"id":"Bad_multi","postconditions":["true false"]}]}`,
			want: "Bad_multi postconditions[0]: expected 1 top-level SMT expression",
		},
		{
			name: "forbidden_command",
			json: `{"package_dir":".","specs":[{"id":"Bad_cmd","preconditions":["(check-sat)"],"postconditions":["true"]}]}`,
			want: "Bad_cmd preconditions[0]: forbidden SMT command",
		},
		{
			name: "comment_injection",
			json: `{"package_dir":".","specs":[{"id":"Bad_comment","postconditions":["true ; comment\n(check-sat)"]}]}`,
			want: "Bad_comment postconditions[0]: SMT comments are not allowed",
		},
		{
			name: "bad_decl_ident",
			json: `{"package_dir":".","specs":[{"id":"Bad_decl","decls":[{"name":"1bad","type":"int"}],"postconditions":["true"]}]}`,
			want: "Bad_decl decls[0].name: identifier",
		},
		{
			name: "bad_decl_len_sym",
			json: `{"package_dir":".","specs":[{"id":"Bad_len","decls":[{"name":"xs","type":"[]byte","len_sym":"(exit)"}],"postconditions":["true"]}]}`,
			want: "unknown field \"len_sym\"",
		},
		{
			name: "bad_return_ident",
			json: `{"package_dir":".","specs":[{"id":"Bad_ret","steps":[{"call":"F","returns":["a b"]}],"postconditions":["true"]}]}`,
			want: "Bad_ret steps[0].returns[0]: invalid character",
		},
		{
			name: "bad_step_arg_expr",
			json: `{"package_dir":".","specs":[{"id":"Bad_arg","steps":[{"call":"F","args":["(check-sat)"]}],"postconditions":["true"]}]}`,
			want: "Bad_arg steps[0].args[0]: forbidden SMT command",
		},
		{
			name: "bad_spec_smt_def_command",
			json: `{"package_dir":".","specs":[{"id":"Bad_def","smt_defs":["(check-sat)"],"postconditions":["true"]}]}`,
			want: "Bad_def smt_defs[0]: forbidden SMT command",
		},
		{
			name: "bad_suite_smt_def_multi_form",
			json: `{"package_dir":".","smt_defs":["(define-fun f ((x Int)) Int (+ x 1)) (define-sort I () Int)"],"specs":[{"id":"S1","postconditions":["true"]}]}`,
			want: "suite.smt_defs[0]: expected 1 top-level SMT expression",
		},
	}

	dir := t.TempDir()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, tc.name+".spec.json")
			if err := os.WriteFile(p, []byte(tc.json), 0644); err != nil {
				t.Fatal(err)
			}
			_, err := LoadSuiteSpec(p)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("LoadSuiteSpec: got %v, want error containing %q", err, tc.want)
			}
		})
	}
}

func TestStandardLibraryPackageDir(t *testing.T) {
	t.Setenv("GNO_DIR", "")
	path := filepath.Join(t.TempDir(), "stdlib.spec.json")
	if err := os.WriteFile(path, []byte(`{"package_dir":"${GOROOT}/src/unicode/utf16","specs":[{"id":"valid","postconditions":["true"]}]}`), 0644); err != nil {
		t.Fatal(err)
	}
	suite, err := LoadSuiteSpec(path)
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := suite.LoadPackage()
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
	pkg, _, err := LoadHarnesses(dir, "VerifyOther")
	if err != nil {
		t.Fatal(err)
	}
	typ := pkg.Pkg.Scope().Lookup("use").Type().(*types.Signature).Params().At(0).Type()
	if !pkg.Sources[typ.(*types.Named).Obj().Pkg()] || len(pkg.Sources) != 2 {
		t.Fatalf("expected only sample and domain source bodies, got %v", pkg.Sources)
	}
}
