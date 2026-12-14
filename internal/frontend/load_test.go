package frontend

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLoadSuiteSpecRejectsInvalidSuites(t *testing.T) {
	cases := []struct {
		name        string
		json        string
		wantSubstrs []string
	}{
		{
			name:        "repeated_cases",
			json:        `{"package_dir":".","specs":[{"cases":[{"id":"lost","postconditions":["false"]}],"cases":[{"id":"kept","postconditions":["true"]}]}]}`,
			wantSubstrs: []string{"specs[0]: duplicate cases"},
		},
		{
			name:        "missing_grouped_id",
			json:        `{"package_dir":".","specs":[{"cases":[{"id":"first"},{}]},{"id":"last"}]}`,
			wantSubstrs: []string{"specs[0].cases[1]: missing id"},
		},
		{
			name:        "duplicate_id_after_group",
			json:        `{"package_dir":".","specs":[{"cases":[{"id":"first"},{"id":"second"}]},{"id":"first"}]}`,
			wantSubstrs: []string{`specs[1]: duplicate spec id "first"`},
		},
		{
			name:        "override_shared_steps",
			json:        `{"package_dir":".","specs":[{"steps":[],"cases":[{"id":"child","steps":null}]}]}`,
			wantSubstrs: []string{"child", "override"},
		},
		{
			name:        "group_preconditions",
			json:        `{"package_dir":".","specs":[{"preconditions":["false"],"cases":[{"id":"child"}]}]}`,
			wantSubstrs: []string{"preconditions"},
		},
		{
			name:        "unknown_field",
			json:        `{"suite_name":"x","package_dir":".","unknown_key":1}`,
			wantSubstrs: []string{"unknown_key"},
		},
		{
			name:        "empty_specs",
			json:        `{"suite_name":"empty","package_dir":".","specs":[]}`,
			wantSubstrs: []string{"specs"},
		},
		{
			name: "duplicate_spec_id",
			json: `{"suite_name":"dup","package_dir":".","specs":[
				{"id":"S1","postconditions":["true"]},
				{"id":" S1 ","postconditions":["true"]}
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
			name: "forbidden_command",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_cmd","preconditions":["(check-sat)"],"postconditions":["true"]}
			]}`,
			wantSubstrs: []string{"Bad_cmd", "preconditions[0]"},
		},
		{
			name: "comment_injection",
			json: `{"suite_name":"s","package_dir":".","specs":[
				{"id":"Bad_comment","postconditions":["true ; comment\n(check-sat)"]}
			]}`,
			wantSubstrs: []string{"Bad_comment", "postconditions[0]"},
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
			_, err := LoadSuiteSpec(p)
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

func TestStandardLibraryPackageDir(t *testing.T) {
	t.Setenv("GNO_DIR", "")
	path := filepath.Join(t.TempDir(), "stdlib.spec.json")
	if err := os.WriteFile(path, []byte(`{"package_dir":"${GOROOT}/src/unicode/utf16"}`), 0644); err != nil {
		t.Fatal(err)
	}
	suite, err := ReadSuiteSpec(path)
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
	if _, err := Load(dir, []string{"x.go"}); err == nil {
		t.Fatal("expected Load to reject a package outside any Go module")
	}
}

func TestValidateSMTIdent(t *testing.T) {
	for name, valid := range map[string]bool{
		"é": false, "x#1": false, "eval": true, "echo": true,
		"aZ09~!@$%^&*_-+=<>.?/": true, "": false, "9x": false,
		"x y": false, "(x)": false, "x;y": false, "x\"y": false, "x|y": false,
	} {
		if err := validateSMTIdent(name); (err == nil) != valid {
			t.Errorf("validateSMTIdent(%q) = %v, want valid=%t", name, err, valid)
		}
	}
}

func TestValidateSpecExpect(t *testing.T) {
	for expect, valid := range map[string]bool{
		"": true, "sat": true, "unsat": true, "error": true, "vacuous": true,
		"unknown": false, "timeout": false, "typo": false,
	} {
		spec := VerificationSpec{ID: "S", Expect: expect}
		err := validateSpec(&spec)
		if (err == nil) != valid {
			t.Errorf("validateSpec(expect=%q) = %v, want valid=%t", expect, err, valid)
		}
	}
}

func TestValidateSpecAcceptsPrefixedKeywordNames(t *testing.T) {
	spec := VerificationSpec{
		Decls: []DeclSpec{{Name: "eval", Type: "int"}},
		Steps: []CallStep{{Call: "Quotient", Args: []string{"eval"}, Returns: []string{"echo"}}},
	}
	if err := validateSpec(&spec); err != nil {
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
	_, err := Load(dir, nil)
	if err == nil || !strings.Contains(err.Error(), "bad.gno:2:10") || !strings.Contains(err.Error(), "chain/runtime") {
		t.Fatalf("import error: %v", err)
	}
}

func TestPredicateQuotedTokens(t *testing.T) {
	const text = "  (= |a \"b\"| \"post_x\"\"quote\" |pre_a|)"
	var spec VerificationSpec
	p, err := spec.Predicate(text)
	if err != nil {
		t.Fatal(err)
	}
	if len(p.Symbols) != 3 || !p.Symbols["="] || !p.Symbols[`a "b"`] || !p.Symbols["pre_a"] {
		t.Fatalf("symbols = %v", p.Symbols)
	}
	if len(p.Literals) != 1 {
		t.Fatalf("literals = %v", p.Literals)
	}
	lit := p.Literals[0]
	if lit.Value != `post_x"quote` || text[lit.Start:lit.End] != `"post_x""quote"` {
		t.Fatalf("literal = %+v", lit)
	}
}
