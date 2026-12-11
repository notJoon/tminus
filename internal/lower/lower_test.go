package lower_test

import (
	"bytes"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

var update = flag.Bool("update", false, "rewrite lowered golden JSON")

func TestLowerGolden(t *testing.T) {
	for _, tc := range []struct {
		name, spec, golden string
		needPinnedGno      bool
	}{
		{"exchange", "testdata/exchange/exchange.spec.json", "testdata/exchange/exchange.program.golden.json", false},
		{"quotient", "testdata/quotient/quotient.spec.json", "testdata/quotient/quotient.program.golden.json", false},
		{"uint256_not", "testdata/uint256/not.spec.json", "testdata/uint256/not.program.golden.json", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.needPinnedGno {
				dir := os.Getenv("GNO_DIR")
				if dir == "" {
					t.Skip("requires GNO_DIR")
				}
				head, err := exec.Command("git", "-C", dir, "rev-parse", "HEAD").Output()
				if err != nil || strings.TrimSpace(string(head)) != "6b2fedcdc1aeb7bbc4f99c3493cea309cddfd5fa" {
					t.Skip("requires pinned uint256 revision")
				}
			}
			t.Chdir(filepath.Join("..", ".."))
			suite, err := frontend.LoadSuiteSpec(tc.spec)
			if err != nil {
				t.Fatalf("LoadSuiteSpec: %v", err)
			}
			pkg, err := suite.LoadPackage()
			if err != nil {
				t.Fatalf("LoadPackage: %v", err)
			}
			draft, err := lower.Lower(pkg, suite)
			if err != nil {
				t.Fatalf("Lower: %v", err)
			}
			checked, err := ircheck.Check(draft)
			if err != nil {
				t.Fatalf("ircheck.Check: %v", err)
			}
			var buf bytes.Buffer
			if err := checked.WriteJSON(&buf); err != nil {
				t.Fatalf("WriteJSON: %v", err)
			}
			got := buf.Bytes()
			if *update {
				if err := os.WriteFile(tc.golden, got, 0644); err != nil {
					t.Fatal(err)
				}
			}
			want, err := os.ReadFile(tc.golden)
			if err != nil {
				t.Fatalf("read golden: %v", err)
			}
			if !bytes.Equal(got, want) {
				t.Fatalf("lowered JSON differs from %s", tc.golden)
			}
		})
	}
}

func TestSelection(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/selection", nil)
	if err != nil {
		t.Fatal(err)
	}
	var files []string
	for _, f := range pkg.Files {
		files = append(files, pkg.Fset.File(f.Pos()).Name())
	}
	if fmt.Sprint(files) != "[testdata/selection/a.gno testdata/selection/b.go]" {
		t.Fatalf("files = %v", files)
	}
	spec := frontend.VerificationSpec{ID: "count", Steps: []frontend.CallStep{{Call: "Count"}}, Decls: []frontend.DeclSpec{{Name: "w", Type: "*Word"}}, Postconditions: []string{"true"}}
	suite := &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{spec}}
	sel, err := lower.Select(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, d := range sel.Decls {
		names = append(names, d.Name())
	}
	if fmt.Sprint(names) != "[Word derived seed init Count]" {
		t.Fatalf("selected %v", names)
	}
	if len(sel.InitOrder) != 2 || sel.InitOrder[0].Lhs[0].Name() != "seed" || sel.InitOrder[1].Lhs[0].Name() != "derived" {
		t.Fatalf("initializers %v", sel.InitOrder)
	}
	suite.Specs[0].SkipInit = true
	sel, err = lower.Select(pkg, suite)
	if err != nil || len(sel.Decls) != 4 || len(sel.InitOrder) != 2 {
		t.Fatalf("skip_init: %v %v", sel, err)
	}

	constSel, err := lower.Select(pkg, &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{
		{ID: "constant", Steps: []frontend.CallStep{{Call: "Constant"}}},
	}})
	if err != nil || len(constSel.Decls) != 2 || constSel.Decls[0].Name() != "Word" || constSel.Decls[1].Name() != "Constant" {
		t.Fatalf("typed constant selection: %v %v", constSel.Decls, err)
	}

	suite.Specs[0].Decls = nil
	suite.Specs[0].Steps[0].Call = "Simple"
	suite.SMTDefs = []string{"(define-sort I () Int)"}
	suite.Specs[0].SMTDefs = []string{"(define-fun one () I 1)"}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	defs := draft.Specs[0].SMTDefs
	if len(defs) != 2 || defs[0].Text != suite.SMTDefs[0] || defs[1].Text != suite.Specs[0].SMTDefs[0] || defs[0].Spec.Field != "suite.smt_defs[0]" || defs[1].Spec.Field != "smt_defs[0]" {
		t.Fatalf("defs = %v", defs)
	}
	suite.Specs[0].Steps[0].Call = "Unused"
	if _, err := lower.Lower(pkg, suite); err == nil || !strings.Contains(err.Error(), "testdata/selection/a.gno:16:17: unsupported call target") {
		t.Fatalf("lower Unused: %v", err)
	}
}

func TestLowerRejectsUnsupportedSpecFeatures(t *testing.T) {
	dir := filepath.Join("..", "..", "testdata", "quotient")
	pkg, err := frontend.Load(dir, []string{"quotient.go"})
	if err != nil {
		t.Fatalf("Load: %v", err)
	}

	cases := []struct {
		name string
		spec frontend.VerificationSpec
		want string
	}{
		{
			name: "unsupported_decl_type",
			spec: frontend.VerificationSpec{
				ID:    "bad_decl_type",
				Decls: []frontend.DeclSpec{{Name: "xs", Type: "[]byte"}},
			},
			want: "decls[0]",
		},
		{
			name: "non_decl_step_arg",
			spec: frontend.VerificationSpec{
				ID:    "bad_arg_lit",
				Decls: []frontend.DeclSpec{{Name: "d", Type: "int"}},
				Steps: []frontend.CallStep{{Call: "Quotient", Args: []string{"3"}, Returns: []string{"r"}}},
			},
			want: "steps[0]",
		},
		{
			name: "step_arg_arity_mismatch",
			spec: frontend.VerificationSpec{
				ID:    "bad_arg_arity",
				Steps: []frontend.CallStep{{Call: "Quotient", Returns: []string{"r"}}},
			},
			want: "steps[0]",
		},
		{
			name: "receiver",
			spec: frontend.VerificationSpec{
				ID:    "bad_recv",
				Steps: []frontend.CallStep{{Receiver: "r", Call: "Quotient"}},
			},
			want: "steps[0]",
		},
		{
			name: "set_array_slot",
			spec: frontend.VerificationSpec{
				ID:    "bad_slot",
				Steps: []frontend.CallStep{{SetArraySlot: "xs", SlotIndex: "0", SlotValue: "1"}},
			},
			want: "steps[0]",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tc.spec.Postconditions = []string{"true"}
			suite := &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{tc.spec}}
			_, err := lower.Lower(pkg, suite)
			if err == nil {
				t.Fatalf("expected error for %s", tc.name)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error %q missing %q", err.Error(), tc.want)
			}
		})
	}
}

func TestUnsupportedControlFlowHasPosition(t *testing.T) {
	for _, tc := range []struct{ name, body, want string }{
		{"backward", "L: if x>0 {goto L}", "backward goto"},
		{"enter_block", "goto L; if x>0 {L: x++}", "jumps into block"},
		{"loop", "for x>0 {goto L}; L: x++", "*ast.ForStmt"},
		{"fallthrough", "switch x{case 0:fallthrough;default:}", "fallthrough"},
		{"break", "switch x{case 0:break}", "break statement"},
		{"type_switch", "switch any(x).(type){case int:}", "*ast.TypeSwitchStmt"},
		{"recursion", "return F(x)", "recursive call"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module fixture\n"), 0600); err != nil {
				t.Fatal(err)
			}
			src := "package fixture\nfunc F(x int) int {\n" + tc.body + "\nreturn x\n}"
			if err := os.WriteFile(filepath.Join(dir, "f.go"), []byte(src), 0600); err != nil {
				t.Fatal(err)
			}
			pkg, err := frontend.Load(dir, nil)
			if err == nil {
				spec := frontend.VerificationSpec{ID: "reject", Decls: []frontend.DeclSpec{{Name: "x", Type: "int"}}, Steps: []frontend.CallStep{{Call: "F", Args: []string{"x"}, Returns: []string{"r"}}}, Postconditions: []string{"true"}}
				_, err = lower.Lower(pkg, &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{spec}})
			}
			if err == nil || !strings.Contains(err.Error(), "f.go:3:") || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v", err)
			}
		})
	}
}

func TestReviewLowering(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/callsbits", []string{"lowering.go"})
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"Copy", "Condition", "Word", "Index", "Unsafe", "Safe", "Ptr"} {
		t.Run(name, func(t *testing.T) {
			spec := frontend.VerificationSpec{ID: name, Postconditions: []string{"true"}}
			switch name {
			case "Word":
				spec.Decls = []frontend.DeclSpec{{Name: "w", Type: "Word"}}
			case "Ptr":
				spec.Steps = []frontend.CallStep{{Call: name, Returns: []string{"r"}}}
				spec.Postconditions = []string{"(= (select post_r_elems_arr 0) 0)"}
			default:
				spec.Steps = []frontend.CallStep{{Call: name}}
			}
			draft, err := lower.Lower(pkg, &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{spec}})
			if name == "Unsafe" {
				if err == nil || !strings.Contains(err.Error(), "lowering.go:38:") || !strings.Contains(err.Error(), "evaluation order") {
					t.Fatalf("assignment order error = %v", err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if _, err = ircheck.Check(draft); err != nil {
				t.Fatal(err)
			}
			if name == "Ptr" {
				body := draft.Funcs[draft.Specs[0].Harness].Body
				raw := body[len(body)-2].(ir.Raw)
				for _, want := range []string{"post_r_ptr", "post_r_elems_arr", "post_r_elems_len"} {
					if !slices.ContainsFunc(raw.Binds, func(b ir.Bind) bool { return b.Name == want }) {
						t.Fatalf("missing %s", want)
					}
				}
			}
		})
	}
}
