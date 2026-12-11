package frontend_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
)

func TestLoadSuiteSpecAndPackage(t *testing.T) {
	specPath := filepath.Join("..", "..", "testdata", "exchange", "exchange.spec.json")
	suite, err := frontend.LoadSuiteSpec(specPath)
	if err != nil {
		t.Fatalf("LoadSuiteSpec failed: %v", err)
	}
	wantDir := filepath.Join("..", "..", "testdata", "exchange")
	if suite.PackageDir != wantDir {
		t.Fatalf("PackageDir = %q, want %q", suite.PackageDir, wantDir)
	}
	if len(suite.Specs) != 2 {
		t.Fatalf("len(Specs) = %d, want 2", len(suite.Specs))
	}

	pkg, err := frontend.Load(suite.PackageDir, suite.Files)
	if err != nil {
		t.Fatalf("Load failed: %v", err)
	}
	if len(pkg.Files) != 1 {
		t.Fatalf("len(Files) = %d, want 1", len(pkg.Files))
	}
	if len(pkg.Info.Defs) == 0 || len(pkg.Info.Uses) == 0 || len(pkg.Info.Types) == 0 {
		t.Fatalf("expected Defs, Uses, and Types to be populated")
	}
}

func TestLoadSuiteSpecRejectsUnknownFields(t *testing.T) {
	tmp := filepath.Join(t.TempDir(), "bad.spec.json")
	if err := os.WriteFile(tmp, []byte(`{"suite_name":"x","package_dir":".","unknown_key":1}`), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := frontend.LoadSuiteSpec(tmp); err == nil {
		t.Fatal("expected unknown field in spec JSON to be rejected")
	}
}

func TestLoadSuiteSpecRejectsInvalidSuites(t *testing.T) {
	cases := []struct {
		name        string
		json        string
		wantSubstrs []string
	}{
		{
			name:        "empty_specs",
			json:        `{"suite_name":"empty","package_dir":".","specs":[]}`,
			wantSubstrs: []string{"specs"},
		},
		{
			name: "duplicate_spec_id",
			json: `{"suite_name":"dup","package_dir":".","specs":[
				{"id":"S1","postconditions":["true"]},
				{"id":"S1","postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"S1"},
		},
		{
			name: "unbalanced_open_paren",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_open","preconditions":["(= x 1"],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_open", "preconditions[0]"},
		},
		{
			name: "unbalanced_close_paren",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_close","postconditions":["(= x 1))"]}
			]}`,
			wantSubstrs: []string{"Bad_close", "postconditions[0]"},
		},
		{
			name: "multi_form_check_sat",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_multi","postconditions":["true (check-sat)"]}
			]}`,
			wantSubstrs: []string{"Bad_multi", "postconditions[0]"},
		},
		{
			name: "forbidden_check_sat",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_cmd","preconditions":["(check-sat)"],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_cmd", "preconditions[0]"},
		},
		{
			name: "forbidden_exit",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_exit","postconditions":["(exit)"]}
			]}`,
			wantSubstrs: []string{"Bad_exit", "postconditions[0]"},
		},
		{
			name: "comment_injection",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_comment","postconditions":["true ; comment\n(check-sat)"]}
			]}`,
			wantSubstrs: []string{"Bad_comment", "postconditions[0]"},
		},
		{
			name: "forbidden_assert_in_expr",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_assert","postconditions":["(assert false)"]}
			]}`,
			wantSubstrs: []string{"Bad_assert", "postconditions[0]"},
		},
		{
			name: "bad_decl_ident",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_decl","decls":[{"name":"1bad","type":"int"}],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_decl", "decls[0]"},
		},
		{
			name: "bad_decl_len_sym",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_len","decls":[{"name":"xs","type":"[]byte","len_sym":"(exit)"}],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_len", "decls[0].len_sym"},
		},
		{
			name: "bad_return_ident",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_ret","steps":[{"call":"F","returns":["a b"]}],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_ret", "steps[0].returns[0]"},
		},
		{
			name: "bad_step_arg_expr",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_arg","steps":[{"call":"F","args":["(check-sat)"]}],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_arg", "steps[0].args[0]"},
		},
		{
			name: "bad_spec_smt_def_command",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_def","smt_defs":["(check-sat)"],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_def", "smt_defs[0]"},
		},
		{
			name: "bad_suite_smt_def_multi_form",
			json: `{"suite_name":"s","package_dir":".","smt_defs":["(define-fun f ((x Int)) Int (+ x 1)) (exit)"],"specs":[
				{"id":"S1","postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"smt_defs[0]"},
		},
	}

	dir := t.TempDir()
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, tc.name+".spec.json")
			if err := os.WriteFile(p, []byte(tc.json), 0644); err != nil {
				t.Fatal(err)
			}
			_, err := frontend.LoadSuiteSpec(p)
			if err == nil {
				t.Fatalf("expected LoadSuiteSpec to reject %s", tc.name)
			}
			msg := err.Error()
			for _, sub := range tc.wantSubstrs {
				if !strings.Contains(msg, sub) {
					t.Fatalf("error %q missing %q", msg, sub)
				}
			}
		})
	}
}

func TestLoadRecordsModuleRelativePaths(t *testing.T) {
	rel := filepath.Join("..", "..", "testdata", "exchange")
	abs, err := filepath.Abs(rel)
	if err != nil {
		t.Fatal(err)
	}
	for _, dir := range []string{rel, abs} {
		pkg, err := frontend.Load(dir, []string{"exchange.go"})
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
	if _, err := frontend.Load(dir, []string{"x.go"}); err == nil {
		t.Fatal("expected Load to reject a package outside any Go module")
	}
}

func TestValidateSMTIdent(t *testing.T) {
	for name, valid := range map[string]bool{
		"é": false, "x#1": false, "eval": true, "echo": true,
		"aZ09~!@$%^&*_-+=<>.?/": true, "": false, "9x": false,
		"x y": false, "(x)": false, "x;y": false, "x\"y": false, "x|y": false,
	} {
		if err := frontend.ValidateSMTIdent(name); (err == nil) != valid {
			t.Errorf("ValidateSMTIdent(%q) = %v, want valid=%t", name, err, valid)
		}
	}
}

func TestValidateSpecAcceptsPrefixedKeywordNames(t *testing.T) {
	spec := frontend.VerificationSpec{
		Decls: []frontend.DeclSpec{{Name: "eval", Type: "int"}},
		Steps: []frontend.CallStep{{Call: "Quotient", Args: []string{"eval"}, Returns: []string{"echo"}}},
	}
	if err := frontend.ValidateSpec(&spec); err != nil {
		t.Fatal(err)
	}
}

func TestLoadRejectsNonStandardImport(t *testing.T) {
	dir := t.TempDir()
	for name, src := range map[string]string{"go.mod": "module example.org/local\n", "bad.gno": "package bad\nimport _ \"chain/runtime\"\n"} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	_, err := frontend.Load(dir, nil)
	if err == nil || !strings.Contains(err.Error(), "bad.gno:2:10") || !strings.Contains(err.Error(), "chain/runtime") {
		t.Fatalf("import error: %v", err)
	}
}
