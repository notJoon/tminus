package lower_test

import (
	"bytes"
	"flag"
	"os"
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

func TestLowerExchangeGolden(t *testing.T) {
	t.Chdir(filepath.Join("..", ".."))
	dir := filepath.Join("testdata", "exchange")
	specPath := filepath.Join(dir, "exchange.spec.json")
	goldenPath := filepath.Join(dir, "exchange.program.golden.json")

	suite, err := frontend.LoadSuiteSpec(specPath)
	if err != nil {
		t.Fatalf("LoadSuiteSpec: %v", err)
	}
	pkg, err := suite.LoadPackage()
	if err != nil {
		t.Fatalf("Load: %v", err)
	}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		t.Fatalf("Lower: %v", err)
	}

	i := slices.IndexFunc(draft.Funcs, func(f ir.Func) bool { return f.Name == "Exchange" })
	if i < 0 {
		t.Fatal("missing lowered function Exchange")
	}
	exchFn := &draft.Funcs[i]
	if len(exchFn.Body) < 6 {
		t.Fatalf("Exchange body too short: %d stmts", len(exchFn.Body))
	}
	// Statements 0 and 1 initialize a and b, then statements 2..5 lower `a, b = b, a`
	// as two RHS Loads followed by two LHS Assigns.
	_, ok2 := exchFn.Body[2].(ir.Load)
	_, ok3 := exchFn.Body[3].(ir.Load)
	_, ok4 := exchFn.Body[4].(ir.Assign)
	_, ok5 := exchFn.Body[5].(ir.Assign)
	if !ok2 || !ok3 || !ok4 || !ok5 {
		t.Fatalf("parallel assignment did not lower to Load, Load, Assign, Assign: %#v", exchFn.Body[2:6])
	}

	checkGolden(t, draft, goldenPath)
}

func TestLowerQuotientGolden(t *testing.T) {
	t.Chdir(filepath.Join("..", ".."))
	dir := filepath.Join("testdata", "quotient")
	specPath := filepath.Join(dir, "quotient.spec.json")
	goldenPath := filepath.Join(dir, "quotient.program.golden.json")
	srcPath := filepath.Join(dir, "quotient.go")

	suite, err := frontend.LoadSuiteSpec(specPath)
	if err != nil {
		t.Fatalf("LoadSuiteSpec: %v", err)
	}
	pkg, err := suite.LoadPackage()
	if err != nil {
		t.Fatalf("Load: %v", err)
	}
	draft, err := lower.Lower(pkg, suite)
	if err != nil {
		t.Fatalf("Lower: %v", err)
	}

	i := slices.IndexFunc(draft.Funcs, func(f ir.Func) bool { return f.Name == "Quotient" })
	if i < 0 {
		t.Fatal("missing lowered function Quotient")
	}
	qFn := &draft.Funcs[i]
	if len(qFn.Body) != 5 {
		t.Fatalf("Quotient body len = %d, want 5: %#v", len(qFn.Body), qFn.Body)
	}
	_, ok0 := qFn.Body[0].(ir.Load)
	eqEv, ok1 := qFn.Body[1].(ir.Eval)
	trap, ok2 := qFn.Body[2].(ir.Trap)
	quoEv, ok3 := qFn.Body[3].(ir.Eval)
	_, ok4 := qFn.Body[4].(ir.Return)
	if !ok0 || !ok1 || eqEv.Op != ir.OpEq || !ok2 || trap.Kind != ir.TrapDivZero || !ok3 || quoEv.Op != ir.OpQuo || !ok4 {
		t.Fatalf("unexpected Quotient lowering order: %#v", qFn.Body)
	}
	src, err := os.ReadFile(srcPath)
	if err != nil {
		t.Fatal(err)
	}
	if trap.Span == nil || string(src[trap.Span.Start:trap.Span.End]) != "12 / d" {
		t.Fatalf("Trap span did not slice to '12 / d': %+v", trap.Span)
	}

	checkGolden(t, draft, goldenPath)
}

func checkGolden(t *testing.T, draft *lower.CoreDraft, goldenPath string) {
	t.Helper()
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
		if err := os.WriteFile(goldenPath, got, 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(goldenPath)
	if err != nil {
		t.Fatalf("read golden: %v", err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("lowered JSON differs from %s", goldenPath)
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
			name: "non_decl_step_arg_literal",
			spec: frontend.VerificationSpec{
				ID:    "bad_arg_lit",
				Decls: []frontend.DeclSpec{{Name: "d", Type: "int"}},
				Steps: []frontend.CallStep{{Call: "Quotient", Args: []string{"3"}, Returns: []string{"r"}}},
			},
			want: "steps[0]",
		},
		{
			name: "non_decl_step_arg_undeclared",
			spec: frontend.VerificationSpec{
				ID:    "bad_arg_unknown",
				Steps: []frontend.CallStep{{Call: "Quotient", Args: []string{"d"}, Returns: []string{"r"}}},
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

func TestLowerRejectsDuplicateTrimmedIDs(t *testing.T) {
	suite := &frontend.SuiteSpec{Specs: []frontend.VerificationSpec{
		{ID: "S", Postconditions: []string{"true"}}, {ID: " S ", Postconditions: []string{"true"}},
	}}
	_, err := lower.Lower(&frontend.TypedPackage{}, suite)
	if err == nil || !strings.Contains(err.Error(), "duplicate spec id") {
		t.Fatalf("want duplicate spec id, got %v", err)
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
