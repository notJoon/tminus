package spec

import (
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/ir"
)

func TestValidateSMTIdent(t *testing.T) {
	for name, valid := range map[string]bool{
		"é": false, "x#1": false,
		"aZ09~!@$%^&*_-+=<>.?/": true, "": false, "9x": false,
		"x y": false, "(x)": false, "x;y": false, "x\"y": false, "x|y": false,
	} {
		if err := validateSMTIdent(name); (err == nil) != valid {
			t.Errorf("validateSMTIdent(%q) = %v, want valid=%t", name, err, valid)
		}
	}
}

func TestValidateSpecExpect(t *testing.T) {
	for expect, valid := range map[ir.Expect]bool{
		"": true, ir.ExpectSat: true, ir.ExpectUnsat: true, ir.ExpectError: true, ir.ExpectVacuous: true,
		"unknown": false, "timeout": false, "typo": false,
	} {
		c := Case{ID: "S", Expect: expect, Postconditions: []string{"true"}}
		err := validateCase(&c)
		if (err == nil) != valid {
			t.Errorf("validateCase(expect=%q) = %v, want valid=%t", expect, err, valid)
		}
	}
}

func TestValidateSpecAcceptsPrefixedKeywordNames(t *testing.T) {
	c := Case{
		Postconditions: []string{"true"},
		Decls:          []Decl{{Name: "eval", Type: "int"}},
		Steps:          []Step{{Call: "Quotient", Args: []string{"eval"}, Returns: []string{"echo"}}},
	}
	if err := validateCase(&c); err != nil {
		t.Fatal(err)
	}
}

func TestResolvePackageDirRelativeAfterGnoDir(t *testing.T) {
	t.Setenv("GNO_DIR", "/gno")
	suite := Suite{PackageDir: "../${GNO_DIR}/pkg"}
	if err := resolvePackageDir("/specs/a.spec.json", &suite); err != nil {
		t.Fatal(err)
	}
	if suite.PackageDir != "/gno/pkg" {
		t.Fatalf("PackageDir = %q, want /gno/pkg", suite.PackageDir)
	}
}

func TestPredicateQuotedTokens(t *testing.T) {
	const text = "  (= |a \"b\"| \"post_x\"\"quote\" |pre_a|)"
	var c Case
	p, err := c.Predicate(text)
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

func TestLoadRejectsInvalidSuites(t *testing.T) {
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
			_, err := Load(p)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("Load: got %v, want error containing %q", err, tc.want)
			}
		})
	}
}

func TestDocumentedSpecFields(t *testing.T) {
	doc, err := os.ReadFile("../../docs/specification.md")
	if err != nil {
		t.Fatal(err)
	}

	var expected []string
	for owner, obj := range map[string]any{
		"Suite": Suite{}, "Case": Case{},
		"Declaration": Decl{}, "Step": Step{},
	} {
		for f := range reflect.TypeOf(obj).Fields() {
			if name, _, _ := strings.Cut(f.Tag.Get("json"), ","); name != "" {
				expected = append(expected, owner+"."+name)
			}
		}
	}
	expected = append(expected, "Group.cases", "Group.decls", "Group.steps")

	sections := map[string]string{
		"### Suite fields": "Suite", "### Grouped cases": "Group", "## Case fields": "Case",
		"### Declarations": "Declaration", "### Verification bounds": "Case", "## Steps": "Step",
	}
	var documented []string
	var owner string
	var fieldTable bool
	for line := range strings.Lines(string(doc)) {
		line = strings.TrimSpace(line)
		if section, ok := sections[line]; ok {
			owner = section
		} else if strings.HasPrefix(line, "## ") {
			owner = ""
		}
		if !strings.HasPrefix(line, "|") {
			fieldTable = false
			continue
		}
		if line == "| Field | Type | Default | Description |" {
			fieldTable = true
			continue
		}
		if fieldTable && strings.HasPrefix(line, "| `") {
			name, _, _ := strings.Cut(line[len("| `"):], "`")
			if owner != "" {
				name = owner + "." + name
			}
			documented = append(documented, name)
		}
	}
	slices.Sort(expected)
	slices.Sort(documented)
	if !slices.Equal(expected, documented) {
		t.Errorf("expected fields %v, documented %v", expected, documented)
	}
}

func TestPredicateCommandCase(t *testing.T) {
	var c Case
	for _, head := range []string{"Eval", "|Eval|"} {
		if _, err := c.Predicate("(= (" + head + " x) x)"); err != nil {
			t.Errorf("%s: %v", head, err)
		}
	}
	for _, head := range []string{"eval", "|eval|"} {
		if _, err := c.Predicate("(= (" + head + " x) x)"); err == nil || !strings.Contains(err.Error(), "forbidden SMT command") {
			t.Errorf("%s: got %v, want forbidden SMT command", head, err)
		}
	}
}

func TestValidateTrimsSpecID(t *testing.T) {
	s := Suite{Specs: []Case{{ID: " a ", Postconditions: []string{"true"}}}}
	normalized, err := s.Validate()
	if err != nil {
		t.Fatal(err)
	}
	if _, err := normalized.Filter("a"); err != nil {
		t.Error(err)
	}
	if s.Specs[0].ID != " a " {
		t.Errorf("Validate changed input ID to %q", s.Specs[0].ID)
	}
}

func TestSnapshotErrorIncludesSpecID(t *testing.T) {
	for _, label := range []string{"mid", "invalid name"} {
		s := Suite{Specs: []Case{{ID: "example", Steps: []Step{{Call: "F", Snapshot: "mid"}, {Call: "F", Snapshot: label}}}}}
		if _, err := s.Validate(); err == nil || !strings.HasPrefix(err.Error(), "spec example steps[1]") {
			t.Errorf("snapshot %q: got %v, want spec example steps[1]", label, err)
		}
	}
}

func TestValidateCaseBoundsAndDecls(t *testing.T) {
	for _, tc := range []struct {
		c    Case
		want string
	}{
		{Case{ID: "empty"}, "spec empty: postconditions must not be empty"},
		{Case{ID: "negative", Postconditions: []string{"true"}, MaxLoopUnroll: -1}, "spec negative: negative max_loop_unroll -1"},
		{Case{ID: "blank", Postconditions: []string{"true"}, Decls: []Decl{{Name: "_", Type: "int"}}}, "spec blank decls[0].name: '_' is not a valid decl name"},
	} {
		_, err := (&Suite{Specs: []Case{tc.c}}).Validate()
		if err == nil || err.Error() != tc.want {
			t.Errorf("%s: got %v, want %q", tc.c.ID, err, tc.want)
		}
	}
	suite := Suite{Specs: []Case{{ID: "default", Outcome: OutcomePanics}}}
	normalized, err := suite.Validate()
	if err != nil {
		t.Fatal(err)
	}
	if got := normalized.Specs[0].MaxLoopUnroll; got != DefaultMaxLoopUnroll || suite.Specs[0].MaxLoopUnroll != 0 {
		t.Errorf("max_loop_unroll: normalized=%d original=%d", got, suite.Specs[0].MaxLoopUnroll)
	}
}
