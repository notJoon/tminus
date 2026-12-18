package lower_test

import (
	"bytes"
	"flag"
	"fmt"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
	tmspec "github.com/notJoon/tminus/internal/spec"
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
			suite, err := tmspec.Load(tc.spec)
			if err != nil {
				t.Fatalf("LoadSuiteSpec: %v", err)
			}
			pkg, err := frontend.LoadSuite(suite)
			if err != nil {
				t.Fatalf("LoadPackage: %v", err)
			}
			draft, err := lower.Suite(pkg, suite)
			if err != nil {
				t.Fatalf("Lower: %v", err)
			}
			checked, err := ircheck.Validate(draft)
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
	spec := tmspec.Case{ID: "count", Steps: []tmspec.Step{{Call: "Count"}}, Decls: []tmspec.Decl{{Name: "w", Type: "*Word"}}, Postconditions: []string{"true"}}
	suite := &tmspec.Suite{Specs: []tmspec.Case{spec}}
	sel, err := callclosure.Build(pkg, suite)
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
	sel, err = callclosure.Build(pkg, suite)
	if err != nil || len(sel.Decls) != 4 || len(sel.InitOrder) != 2 {
		t.Fatalf("skip_init: %v %v", sel, err)
	}

	constSel, err := callclosure.Build(pkg, &tmspec.Suite{Specs: []tmspec.Case{
		{ID: "constant", Steps: []tmspec.Step{{Call: "Constant"}}},
	}})
	if err != nil || len(constSel.Decls) != 2 || constSel.Decls[0].Name() != "Word" || constSel.Decls[1].Name() != "Constant" {
		t.Fatalf("typed constant selection: %v %v", constSel.Decls, err)
	}

	suite.Specs[0].Decls = nil
	suite.Specs[0].Steps[0].Call = "Simple"
	suite.SMTDefs = []string{"(define-sort I () Int)"}
	suite.Specs[0].SMTDefs = []string{"(define-fun one () I 1)"}
	draft, err := lower.Suite(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	defs := draft.Specs[0].SMTDefs
	if len(defs) != 2 || defs[0].Text != suite.SMTDefs[0] || defs[1].Text != suite.Specs[0].SMTDefs[0] || defs[0].Spec.Field != "suite.smt_defs[0]" || defs[1].Spec.Field != "smt_defs[0]" {
		t.Fatalf("defs = %v", defs)
	}
	suite.Specs[0].Steps[0].Call = "Unused"
	if _, err := lower.Suite(pkg, suite); err == nil || !strings.Contains(err.Error(), "testdata/selection/a.gno:16:17: unsupported call target") {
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
		spec tmspec.Case
		want string
	}{
		{
			name: "unsupported_decl_type",
			spec: tmspec.Case{
				ID:    "bad_decl_type",
				Decls: []tmspec.Decl{{Name: "xs", Type: "chan byte"}},
			},
			want: "decls[0]",
		},
		{
			name: "misspelled_step_arg",
			spec: tmspec.Case{
				ID:    "bad_arg_typo",
				Decls: []tmspec.Decl{{Name: "d", Type: "int"}},
				Steps: []tmspec.Step{{Call: "Quotient", Args: []string{"dd"}, Returns: []string{"r"}}},
			},
			want: "steps[0].args[0]",
		},
		{
			name: "step_arg_int_overflow",
			spec: tmspec.Case{
				ID:    "bad_arg_overflow",
				Steps: []tmspec.Step{{Call: "Quotient", Args: []string{"9223372036854775808"}, Returns: []string{"r"}}},
			},
			want: "steps[0].args[0]",
		},
		{
			name: "step_arg_int_underflow",
			spec: tmspec.Case{
				ID:    "bad_arg_underflow",
				Steps: []tmspec.Step{{Call: "Quotient", Args: []string{"-9223372036854775809"}, Returns: []string{"r"}}},
			},
			want: "steps[0].args[0]",
		},
		{
			name: "step_arg_expr_unsupported",
			spec: tmspec.Case{
				ID:    "bad_arg_expr",
				Decls: []tmspec.Decl{{Name: "d", Type: "int"}},
				Steps: []tmspec.Step{{Call: "Quotient", Args: []string{"(+ d 1)"}, Returns: []string{"r"}}},
			},
			want: "steps[0].args[0]",
		},
		{
			name: "step_arg_arity_mismatch",
			spec: tmspec.Case{
				ID:    "bad_arg_arity",
				Steps: []tmspec.Step{{Call: "Quotient", Returns: []string{"r"}}},
			},
			want: "steps[0]",
		},
		{
			name: "receiver",
			spec: tmspec.Case{
				ID:    "bad_recv",
				Steps: []tmspec.Step{{Receiver: "r", Call: "Quotient"}},
			},
			want: "steps[0]",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tc.spec.Postconditions = []string{"true"}
			suite := &tmspec.Suite{Specs: []tmspec.Case{tc.spec}}
			_, err := lower.Suite(pkg, suite)
			if err == nil {
				t.Fatalf("expected error for %s", tc.name)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error %q missing %q", err.Error(), tc.want)
			}
		})
	}
}

func TestCalleeDiagnosticPath(t *testing.T) {
	dir := t.TempDir()
	const src = `package fixture
func F() { middle() }
func middle() { deep() }
func deep() { s := "x"; _ = s[:] }
func other(xs ...int) {}
func G() { other(1) }
`
	for file, text := range map[string]string{"go.mod": "module fixture\n", "f.go": src} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	for name, path := range map[string]string{"F": "F → middle → deep", "G": "G → other"} {
		root := pkg.Pkg.Scope().Lookup(name).(*types.Func)
		_, err := lower.Func(pkg, root, lower.ModeFunction)
		if err == nil || !strings.HasSuffix(err.Error(), " (reached via "+path+")") || strings.Count(err.Error(), " (reached via ") != 1 {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

func TestUnsupportedOperationsHavePosition(t *testing.T) {
	for _, tc := range []struct{ name, body, want string }{
		{"append", "var xs []int; return len(append(xs, x))", "unsupported builtin append"},
		{"defer_panic", `defer panic("x")`, "unsupported deferred builtin panic"},
		{"unsafe_add", "_ = unsafe.Add(nil, x)", "unsupported builtin unsafe.Add"},
		{"float_slice", "var xs []float64; return len(xs)", "unsupported slice element type float64: only integer, boolean and string elements are modeled"},
		{"struct_slice", "var xs []struct{}; return len(xs)", "unsupported slice element type struct{}: only integer, boolean and string elements are modeled"},
		{"struct_array", "var xs [1]struct{}; _ = xs", "unsupported array element type struct{}: only integer, boolean and string elements are modeled"},
		{"zero_size_pointer_eq", "var a, c struct{}; if &a == &c { x++ }", "unsupported comparison of pointers to zero-size type"},
		{"string_less", `s:=""; _ = s < "x"`, "unsupported string <:"},
		{"string_greater", `s:=""; _ = s > "x"`, "unsupported string >:"},
		{"string_copy", `_ = copy([]byte{}, "x")`, "unsupported string copy:"},
		{"string_convert", `_ = string(x)`, "unsupported string conversion:"},
		{"string_runtime_min", `s:=""; _ = min(s, "x")`, "unsupported string min:"},
		{"string_min", `_ = min("a", "b")`, "unsupported string min:"},
		{"string_index", `s:="x"; return int(s[0])`, "unsupported string index:"},
		{"string_range", `for range "a" {}`, "unsupported string range:"},
		{"string_slice", `s:="x"; _ = s[:]`, "unsupported string slice:"},
		{"backward", "L: if x>0 {goto L}", "backward goto"},
		{"enter_block", "goto L; if x>0 {L: x++}", "jumps into block"},
		{"loop_variable_address", "for i:=0;i<3;i++ { p:=&i; x+=*p }", "address of loop variable i"},
		{"range", "for range map[int]int{} { x++ }", "*ast.RangeStmt"},
		{"fallthrough", "switch x{case 0:fallthrough;default:}", "fallthrough"},
		{"break", "switch x{case 0:break}", "break statement"},
		{"impossible_assertion", "var e error; _ = e.(int)", "int does not implement error"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module fixture\n"), 0600); err != nil {
				t.Fatal(err)
			}
			header := "package fixture\n"
			if tc.name == "unsafe_add" {
				header = "package fixture; import \"unsafe\"\n"
			}
			src := header + "func F(x int) int {\n" + tc.body + "\nreturn x\n}"
			line := "f.go:3:"
			if err := os.WriteFile(filepath.Join(dir, "f.go"), []byte(src), 0600); err != nil {
				t.Fatal(err)
			}
			pkg, err := frontend.Load(dir, nil)
			if err == nil {
				spec := tmspec.Case{ID: "reject", Decls: []tmspec.Decl{{Name: "x", Type: "int"}}, Steps: []tmspec.Step{{Call: "F", Args: []string{"x"}, Returns: []string{"r"}}}, Postconditions: []string{"true"}}
				var prog *ir.Program
				prog, err = lower.Suite(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
				if err == nil {
					_, err = ircheck.Validate(prog)
				}
			}
			if err == nil || !strings.Contains(err.Error(), line) || !strings.Contains(err.Error(), tc.want) {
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
			spec := tmspec.Case{ID: name, Postconditions: []string{"true"}}
			switch name {
			case "Word":
				spec.Decls = []tmspec.Decl{{Name: "w", Type: "Word"}}
			case "Ptr":
				spec.Steps = []tmspec.Step{{Call: name, Returns: []string{"r"}}}
				spec.Postconditions = []string{"(= (select post_r_elems_arr 0) 0)"}
			default:
				spec.Steps = []tmspec.Step{{Call: name}}
			}
			draft, err := lower.Suite(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
			if name == "Unsafe" {
				if err == nil || !strings.Contains(err.Error(), "lowering.go:38:") || !strings.Contains(err.Error(), "evaluation order") {
					t.Fatalf("assignment order error = %v", err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if _, err = ircheck.Validate(draft); err != nil {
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

func TestLowerStepIntLiterals(t *testing.T) {
	pkg, err := frontend.Load("../../internal/semantics/callsbits", []string{"calls.go"})
	if err != nil {
		t.Fatal(err)
	}
	lowerPkg, err := frontend.Load("../../testdata/callsbits", []string{"lowering.go"})
	if err != nil {
		t.Fatal(err)
	}

	valid := []struct {
		name  string
		pkg   *frontend.Package
		decls []tmspec.Decl
		step  tmspec.Step
	}{
		{"signed_bounds_min", pkg, nil, tmspec.Step{Call: "Shift", Args: []string{"-128", "-9223372036854775808"}, Returns: []string{"r"}}},
		{"signed_bounds_max", pkg, nil, tmspec.Step{Call: "Shift", Args: []string{"127", "9223372036854775807"}, Returns: []string{"r"}}},
		{"unsigned8_bounds", pkg, nil, tmspec.Step{Call: "Logic", Args: []string{"0", "255"}, Returns: []string{"r"}}},
		{"unsigned64_bounds", pkg, nil, tmspec.Step{Call: "Add", Args: []string{"0", "18446744073709551615", "1"}, Returns: []string{"a", "b"}}},
		{"named_int_arg", lowerPkg, nil, tmspec.Step{Call: "EchoWord", Args: []string{"255"}, Returns: []string{"r"}}},
		{"value_receiver_and_literal", pkg, []tmspec.Decl{{Name: "w", Type: "Word"}}, tmspec.Step{Receiver: "w", Call: "Word.shifted", Args: []string{"3"}, Returns: []string{"r"}}},
		{"mixed_decl_and_literal", pkg, []tmspec.Decl{{Name: "x", Type: "int8"}}, tmspec.Step{Call: "Shift", Args: []string{"x", "2"}, Returns: []string{"r"}}},
	}
	for _, tc := range valid {
		t.Run("ok_"+tc.name, func(t *testing.T) {
			spec := tmspec.Case{
				ID:             tc.name,
				Decls:          tc.decls,
				Steps:          []tmspec.Step{tc.step},
				Postconditions: []string{"true"},
			}
			draft, err := lower.Suite(tc.pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
			if err != nil {
				t.Fatalf("Lower: %v", err)
			}
			if _, err := ircheck.Validate(draft); err != nil {
				t.Fatalf("Check: %v", err)
			}
		})
	}

	invalid := []struct {
		name  string
		pkg   *frontend.Package
		decls []tmspec.Decl
		step  tmspec.Step
		want  string
	}{
		{"int8_underflow", pkg, nil, tmspec.Step{Call: "Shift", Args: []string{"-129", "0"}}, "steps[0].args[0]"},
		{"int8_overflow", pkg, nil, tmspec.Step{Call: "Shift", Args: []string{"128", "0"}}, "steps[0].args[0]"},
		{"uint8_negative", pkg, nil, tmspec.Step{Call: "Logic", Args: []string{"-1", "0"}}, "steps[0].args[0]"},
		{"uint8_overflow", pkg, nil, tmspec.Step{Call: "Logic", Args: []string{"0", "256"}}, "steps[0].args[1]"},
		{"uint64_overflow", pkg, nil, tmspec.Step{Call: "Add", Args: []string{"18446744073709551616", "0", "0"}}, "steps[0].args[0]"},
		{"named_uint8_overflow", lowerPkg, nil, tmspec.Step{Call: "EchoWord", Args: []string{"256"}}, "steps[0].args[0]"},
		{"named_uint8_negative", lowerPkg, nil, tmspec.Step{Call: "EchoWord", Args: []string{"-1"}}, "steps[0].args[0]"},
		{"non_decimal_plus", pkg, nil, tmspec.Step{Call: "Shift", Args: []string{"+1", "0"}}, "steps[0].args[0]"},
		{"non_decimal_hex", pkg, nil, tmspec.Step{Call: "Logic", Args: []string{"0x10", "0"}}, "steps[0].args[0]"},
		{"bool_param_literal", pkg, nil, tmspec.Step{Call: "Sequence", Args: []string{"0"}}, "steps[0].args[0]"},
		{"ptr_param_literal", pkg, nil, tmspec.Step{Call: "PointerRead", Args: []string{"0"}}, "steps[0].args[0]"},
		{"literal_receiver", pkg, nil, tmspec.Step{Receiver: "0", Call: "Word.shifted", Args: []string{"1"}}, "steps[0].receiver"},
		{"typo_receiver", pkg, nil, tmspec.Step{Receiver: "typo", Call: "Word.shifted", Args: []string{"1"}}, "steps[0].receiver"},
	}
	for _, tc := range invalid {
		t.Run("err_"+tc.name, func(t *testing.T) {
			spec := tmspec.Case{
				ID:             tc.name,
				Decls:          tc.decls,
				Steps:          []tmspec.Step{tc.step},
				Postconditions: []string{"true"},
			}
			_, err := lower.Suite(tc.pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestInvalidObservations(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/structs", nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"m.Inner.Bytes[i]", "m.Inner.Bytes[2]", "m.Inner.Missing", "missing.X"} {
		spec := tmspec.Case{ID: "invalid", Decls: []tmspec.Decl{{Name: "m", Type: "Links"}, {Name: "i", Type: "int"}}, Observe: []string{path}, Postconditions: []string{"true"}}
		_, err := lower.Suite(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
		if err == nil || !strings.Contains(err.Error(), "observe[0]") {
			t.Errorf("%s: got %v", path, err)
		}
	}
}

func TestUnknownContractTarget(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/boundaries", nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, key := range []string{"Hiddden", "example.net/dep.Identity", "Reader.ReadValue"} {
		spec := tmspec.Case{ID: "bad_contract", Contracts: map[string][]string{key: {"true"}}}
		_, err := callclosure.Build(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
		if want := fmt.Sprintf("spec bad_contract: unknown contract function %q", key); err == nil || err.Error() != want {
			t.Errorf("got %v, want %s", err, want)
		}
	}
}

func TestOpaqueFunctionInputErrors(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/boundaries", nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name   string
		opaque []string
		reason string
	}{
		{"Missing", nil, "unknown opaque function"},
		{"Hidden", []string{"Hidden"}, "duplicate opaque target"},
		{"ReadValue", nil, "cannot snapshot reachable"},
		{"Record.Read", nil, "field Other"},
	} {
		spec := tmspec.Case{ID: "bad", Opaque: tc.opaque, OpaqueFunction: []string{tc.name}}
		_, err := callclosure.Build(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
		if err == nil || !strings.Contains(err.Error(), "spec bad opaque_function[0]") || !strings.Contains(err.Error(), tc.reason) {
			t.Errorf("%s: %v", tc.name, err)
		}
	}
	spec := tmspec.Case{ID: "bad", Opaque: []string{"Hidden", "Hidden"}}
	_, err = callclosure.Build(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
	if err == nil || !strings.Contains(err.Error(), `spec bad opaque[1]: duplicate opaque target "Hidden"`) {
		t.Fatalf("duplicate opaque: %v", err)
	}

}

func TestGenericReadsConstantTable(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module fixture\n"), 0600); err != nil {
		t.Fatal(err)
	}
	const src = `package fixture
type Pair struct{ A, B int }
var rows [1][2]int
var tbl = map[int]Pair{1: {len(rows[0]), 7}}
func get[T any](k int, _ T) int { return tbl[k].A }
func Lookup(k int) int { return get(k, 0) }
`
	if err := os.WriteFile(filepath.Join(dir, "f.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	spec := tmspec.Case{ID: "lookup", Decls: []tmspec.Decl{{Name: "k", Type: "int"}}, Steps: []tmspec.Step{{Call: "Lookup", Args: []string{"k"}, Returns: []string{"r"}}}, Postconditions: []string{"true"}}
	draft, err := lower.Suite(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := ircheck.Validate(draft); err != nil {
		t.Fatal(err)
	}
}

func TestPanicArgumentEvaluation(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module fixture\n"), 0600); err != nil {
		t.Fatal(err)
	}
	const src = `package fixture
import "fmt"
type T int
func (p *T) bump() int { *p++; return int(*p) }
func local(p *T) int { return p.bump() }
func Nested(p *T) { panic(fmt.Sprint(local(p))) }
func Method(p *T) { panic(p.bump()) }
func External(p *T) { panic(fmt.Sprint(p)) }
func Simple(p *T) { panic(1 / int(*p)) }
func Strings(p *T) { panic("stop") }
func Nil(p *T) { panic(nil) }
func Indirect(p *T) { panic((func() int { return 1 })()) }
func Unsupported(p *T) { panic(1.5) }
type Stringer int
func (p *Stringer) String() string { *p = 2; return "changed" }
func FormatMethod(p *T) { var x Stringer; panic(fmt.Sprint(&x)) }
`
	if err := os.WriteFile(filepath.Join(dir, "f.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	// payload matches the lowered statement that must precede the panic trap.
	isBump := func(draft *ir.Program, s ir.Stmt) bool {
		c, ok := s.(ir.Call)
		return ok && c.Callee.Kind == ir.CalleeFunc && draft.Funcs[c.Callee.Func].Name == "T.bump"
	}
	isDivZero := func(_ *ir.Program, s ir.Stmt) bool {
		trap, ok := s.(ir.Trap)
		return ok && trap.Kind == ir.TrapDivZero && trap.Span != nil && src[trap.Span.Start:trap.Span.End] == "1 / int(*p)"
	}
	for _, tc := range []struct {
		name, wantErr string
		payload       func(*ir.Program, ir.Stmt) bool
	}{
		{name: "Nested"}, {name: "External"}, {name: "Strings"}, {name: "Nil"},
		{name: "Method", payload: isBump},
		{name: "Simple", payload: isDivZero},
		{name: "Indirect", wantErr: "f.go:12:29: unsupported call target"},
		{name: "Unsupported", wantErr: "f.go:13:32: unsupported Go type float64"},
		{name: "FormatMethod", wantErr: "unsupported panic formatting"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := tmspec.Case{ID: "test", Decls: []tmspec.Decl{{Name: "p", Type: "*T"}}, Steps: []tmspec.Step{{Call: tc.name, Args: []string{"p"}}}, Postconditions: []string{"true"}}
			draft, err := lower.Suite(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
			if tc.wantErr != "" {
				if err == nil || !strings.Contains(err.Error(), tc.wantErr) {
					t.Fatalf("got %v, want %q", err, tc.wantErr)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if _, err := ircheck.Validate(draft); err != nil {
				t.Fatal(err)
			}
			if tc.payload == nil {
				return
			}
			fn := slices.IndexFunc(draft.Funcs, func(f ir.Func) bool { return f.Name == tc.name })
			if fn < 0 {
				t.Fatalf("missing lowered function %s", tc.name)
			}
			body := draft.Funcs[fn].Body
			panicAt := slices.IndexFunc(body, func(s ir.Stmt) bool {
				trap, ok := s.(ir.Trap)
				return ok && trap.Kind == ir.TrapPanic
			})
			payloadAt := slices.IndexFunc(body, func(s ir.Stmt) bool { return tc.payload(draft, s) })
			if payloadAt < 0 || payloadAt >= panicAt {
				t.Fatalf("payload statement at %d, panic trap at %d", payloadAt, panicAt)
			}
		})
	}
}

func TestScanRejectsImpurePremise(t *testing.T) {
	pkg, err := frontend.LoadProduction("../../testdata/safety")
	if err != nil {
		t.Fatal(err)
	}
	_, err = lower.Func(pkg, pkg.Pkg.Scope().Lookup("ImpurePremise").(*types.Func), lower.ModeScan)
	if err == nil || !strings.Contains(err.Error(), "scan premise must read inputs") {
		t.Fatalf("unexpected scan diagnostic: %v", err)
	}
}

func TestSelectedDeclarationDiagnostics(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/lowering", nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ call, want string }{
		{"Invoke", "lazy.go:29:24: call through lowering.Visitor is unsupported: function values model equality only"},
		{"Register", "lazy.go:31:26: method Events: unsupported Go type chan int"},
		{"Outside", "comparison.go:30:36: comparison type lowering.Second outside implementors of lowering.Kind"},
		{"Local", "variadic.go:12:1: func collect: variadic parameter requires packing arguments into a callee slice"},
		{"admitText", "generic.go:3:1: unsupported generic declaration admitText"},
	} {
		spec := tmspec.Case{ID: "reject", Steps: []tmspec.Step{{Call: tc.call}}, Postconditions: []string{"true"}}
		_, err := lower.Suite(pkg, &tmspec.Suite{Implementors: map[string][]string{"Kind": {"First"}}, Specs: []tmspec.Case{spec}})
		if err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: got %v, want %q", tc.call, err, tc.want)
		}
	}
}

func TestSliceFieldIndexLowers(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/lowering", nil)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := lower.Func(pkg, pkg.Pkg.Scope().Lookup("FirstValue").(*types.Func), lower.ModeFunction); err != nil {
		t.Fatal(err)
	}
}

func TestAssertionWorldMembership(t *testing.T) {
	pkg, err := frontend.Load("../../testdata/lowering", nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ call, pos string }{
		{"AssertOutside", "comparison.go:32:44"}, {"SwitchOutside", "comparison.go:35:7"},
	} {
		spec := tmspec.Case{ID: tc.call, Decls: []tmspec.Decl{{Name: "k", Type: "Kind"}}, Steps: []tmspec.Step{{Call: tc.call, Args: []string{"k"}}}, Postconditions: []string{"true"}}
		for _, world := range [][]string{{"First"}, {"Second"}, {}} {
			_, err := lower.Suite(pkg, &tmspec.Suite{Implementors: map[string][]string{"Kind": world}, Specs: []tmspec.Case{spec}})
			if len(world) == 1 && world[0] == "First" {
				want := tc.pos + ": assertion type lowering.Second outside implementors of lowering.Kind"
				if err == nil || !strings.Contains(err.Error(), want) {
					t.Errorf("%s: got %v, want %q", tc.call, err, want)
				}
			} else if err != nil {
				t.Errorf("%s %v: %v", tc.call, world, err)
			}
		}
	}
}

func TestSelectedInterfaceMethodKeepsGoIndex(t *testing.T) {
	suite, err := tmspec.Load("../../testdata/lowering/lazy.spec.json")
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.LoadSuite(suite)
	if err != nil {
		t.Fatal(err)
	}
	draft, err := lower.Suite(pkg, suite)
	if err != nil {
		t.Fatal(err)
	}
	for _, ty := range draft.Types {
		if named, ok := ty.(ir.NamedType); ok && named.Name == "Store" {
			methods := draft.Types[named.Underlying].(ir.InterfaceType).Methods
			if len(methods) != 1 || methods[0].Name != "Value" || methods[0].Index != 3 || len(methods[0].Results) != 1 {
				t.Fatalf("Store methods = %+v", methods)
			}
			if _, err := ircheck.Validate(draft); err != nil {
				t.Fatal(err)
			}
			return
		}
	}
	t.Fatal("missing Store")
}

func TestPanicPayloadStringFormatting(t *testing.T) {
	src := `package p
import (
	"fmt"
	"strconv"
)
func Check(x, d int) int {
	if x < 0 {
		panic("negative: " + strconv.Itoa(x))
	}
	if x == 0 {
		panic(fmt.Sprintf("zero div=%d", 10/d))
	}
	return x
}
`
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/p\ngo 1.24\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	suite := &tmspec.Suite{
		Specs: []tmspec.Case{{
			ID:             "check_positive",
			Decls:          []tmspec.Decl{{Name: "x", Type: "int"}, {Name: "d", Type: "int"}},
			Preconditions:  []string{"(> pre_x 0)"},
			Steps:          []tmspec.Step{{Call: "Check", Args: []string{"x", "d"}, Returns: []string{"r"}}},
			Postconditions: []string{"(= post_r pre_x)"},
		}},
	}
	prog, err := lower.Suite(pkg, suite)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}
	if _, err := ircheck.Validate(prog); err != nil {
		t.Fatalf("ircheck failed: %v", err)
	}
	// Verify that 10/d inside panic(fmt.Sprintf(...)) still emitted TrapDivZero!
	var sawDivZero, sawPanic bool
	var walk func([]ir.Stmt)
	walk = func(stmts []ir.Stmt) {
		for _, s := range stmts {
			switch s := s.(type) {
			case ir.Trap:
				if s.Kind == ir.TrapDivZero {
					sawDivZero = true
				}
				if s.Kind == ir.TrapPanic {
					sawPanic = true
				}
			case ir.If:
				walk(s.Then)
				walk(s.Else)
			}
		}
	}
	for _, fn := range prog.Funcs {
		if fn.Name == "Check" {
			walk(fn.Body)
		}
	}
	if !sawDivZero || !sawPanic {
		t.Fatalf("expected both TrapDivZero (%v) and TrapPanic (%v)", sawDivZero, sawPanic)
	}
}

func TestDeferAndMutexLowering(t *testing.T) {
	src := `package p
import "sync"

type Counter struct {
	mtx sync.Mutex
	val int
}

func (c *Counter) Add(x int) int {
	c.mtx.Lock()
	defer c.mtx.Unlock()
	c.val += x
	return c.val
}

func LifoAndNamedReturn(flag bool) (out int) {
	out = 1
	defer func() {
		out = out*10 + 2
	}()
	if flag {
		defer func() {
			out = out*10 + 3
		}()
	}
	return
}

func MutexMethodExpr() { (*sync.Mutex).Lock(nil) }
func MutexIndex(i int) { var a [2]sync.Mutex; a[i].Lock() }

func DeferInLoop(n int) {
	for i := 0; i < n; i++ {
		defer func() {}()
	}
}
`
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/p\ngo 1.24\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	suite := &tmspec.Suite{
		Specs: []tmspec.Case{
			{
				ID:             "mutex_add",
				Decls:          []tmspec.Decl{{Name: "c", Type: "*Counter"}, {Name: "x", Type: "int"}},
				Preconditions:  []string{"(not (= pre_c nil))", "(= pre_c.val 1)", "(= pre_x 2)"},
				Steps:          []tmspec.Step{{Receiver: "c", Call: "Counter.Add", Args: []string{"x"}, Returns: []string{"r"}}},
				Postconditions: []string{"(= post_r 3)"},
			},
			{
				ID:             "lifo_defer",
				Decls:          []tmspec.Decl{{Name: "flag", Type: "bool"}},
				Steps:          []tmspec.Step{{Call: "LifoAndNamedReturn", Args: []string{"flag"}, Returns: []string{"r"}}},
				Postconditions: []string{"(ite pre_flag (= post_r 132) (= post_r 12))"},
			},
		},
	}
	prog, err := lower.Suite(pkg, suite)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}
	if _, err := ircheck.Validate(prog); err != nil {
		t.Fatalf("ircheck failed: %v", err)
	}

	for _, name := range []string{"MutexMethodExpr", "MutexIndex"} {
		fn := pkg.Pkg.Scope().Lookup(name).(*types.Func)
		if _, err := lower.Func(pkg, fn, lower.ModeFunction); err == nil || !strings.Contains(err.Error(), "unsupported") {
			t.Errorf("%s: expected unsupported receiver, got %v", name, err)
		}
	}

	// Defer inside loop must still be rejected cleanly.
	badSuite := &tmspec.Suite{
		Specs: []tmspec.Case{{
			ID:             "loop_defer",
			Decls:          []tmspec.Decl{{Name: "n", Type: "int"}},
			Steps:          []tmspec.Step{{Call: "DeferInLoop", Args: []string{"n"}}},
			Postconditions: []string{"true"},
		}},
	}
	if _, err := lower.Suite(pkg, badSuite); err == nil || !strings.Contains(err.Error(), "unsupported defer inside loop") {
		t.Fatalf("expected loop defer rejection, got %v", err)
	}
}

func TestSliceMakeLiteralAndRangeLowering(t *testing.T) {
	src := `package p

func SumSlice(a, b int) int {
	s := []int{a, b}
	total := 0
	for _, v := range s {
		total += v
	}
	return total
}

func InvertWords(x uint64) uint64 {
	s := make([]uint64, 2)
	s[0] = x
	for i := range s {
		s[i] = ^s[i]
	}
	return s[0]
}
`
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/p\ngo 1.24\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	suite := &tmspec.Suite{
		Specs: []tmspec.Case{
			{
				ID:             "sum_slice",
				Decls:          []tmspec.Decl{{Name: "a", Type: "int"}, {Name: "b", Type: "int"}},
				Preconditions:  []string{"(= pre_a 10)", "(= pre_b 20)"},
				Steps:          []tmspec.Step{{Call: "SumSlice", Args: []string{"a", "b"}, Returns: []string{"r"}}},
				Postconditions: []string{"(= post_r 30)"},
			},
			{
				ID:             "invert_words",
				Decls:          []tmspec.Decl{{Name: "x", Type: "uint64"}},
				Steps:          []tmspec.Step{{Call: "InvertWords", Args: []string{"x"}, Returns: []string{"r"}}},
				Postconditions: []string{"(= post_r (- 18446744073709551615 pre_x))"},
			},
		},
	}
	prog, err := lower.Suite(pkg, suite)
	if err != nil {
		t.Fatalf("Lower failed: %v", err)
	}
	if _, err := ircheck.Validate(prog); err != nil {
		t.Fatalf("ircheck failed: %v", err)
	}
}

func TestResliceEmitsLenOnlyWithoutHigh(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/p\ngo 1.24\n"), 0600); err != nil {
		t.Fatal(err)
	}
	src := "package p\n\nfunc Bounded(s []int) []int { return s[1:2] }\n\nfunc Open(s []int) []int { return s[1:] }\n"
	if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	for name, want := range map[string]int{"Bounded": 0, "Open": 1} {
		prog, err := lower.Func(pkg, pkg.Pkg.Scope().Lookup(name).(*types.Func), lower.ModeFunction)
		if err != nil {
			t.Fatal(err)
		}
		fn := slices.IndexFunc(prog.Funcs, func(f ir.Func) bool { return f.Name == name })
		if fn < 0 {
			t.Fatalf("missing lowered function %s", name)
		}
		got := 0
		for _, s := range prog.Funcs[fn].Body {
			if e, ok := s.(ir.Eval); ok && e.Op == ir.OpLen {
				got++
			}
		}
		if got != want {
			t.Errorf("%s: %d len evals, want %d", name, got, want)
		}
	}
}

func TestImportedTypes(t *testing.T) {
	dir := t.TempDir()
	for name, src := range map[string]string{
		"go.mod": "module fixture\ngo 1.27\n",
		"dep/types.go": `package ext
type Float float64
type Array [1]complex128
type Values []struct{ X int }
type private int
type Public = private
type Generic[T any] [1]T`,
		"other/types.go": "package ext\ntype Values int",
		"f.go": `package fixture
import alias "fixture/dep"
func Equal(x alias.Float) bool { return x == x }
func Compare(x alias.Array) bool { return x != x }
func Make() alias.Values { return make(alias.Values, 1) }
func Dynamic(n int) alias.Values { return make(alias.Values, n) }
func Reslice(x alias.Values) alias.Values { return x[:] }
func Index(x alias.Values) int { return x[0].X }
func Capacity(x alias.Values) int { return cap(x) }
func Copy(x alias.Values) int { return copy(x, x) }
func Range(x alias.Values) { for _, v := range x { _ = v } }
func Length(x alias.Values) int { return len(x) }`,
		"a.go": "package fixture\nimport \"fixture/dep\"\ntype A = ext.Values",
		"b.go": "package fixture\nimport \"fixture/other\"\ntype B = ext.Values",
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := frontend.Load(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		typ   string
		valid bool
	}{
		{"alias.Values", true}, {"*alias.Values", true}, {"alias.Generic[int]", true},
		{"alias.private", false}, {"alias.Generic", false}, {"ext.Values", false},
		{"[]alias.Generic", false}, {"alias.Generic[int, int]", false},
	} {
		t.Run(tc.typ, func(t *testing.T) {
			spec := tmspec.Case{ID: "decl", Decls: []tmspec.Decl{{Name: "x", Type: tc.typ}}, Postconditions: []string{"true"}}
			prog, err := lower.Suite(pkg, &tmspec.Suite{Specs: []tmspec.Case{spec}})
			if err == nil {
				_, err = ircheck.Validate(prog)
			}
			if (err == nil) != tc.valid {
				t.Fatalf("valid = %t, got %v", tc.valid, err)
			}
		})
	}
	for _, tc := range []struct{ fn, want string }{
		{"Equal", "unsupported Go type float64"}, {"Compare", "unsupported array element type complex128: only integer, boolean and string elements are modeled"},
		{"Dynamic", "f.go:6:43: unsupported make type"}, {"Make", "f.go:5:35: unsupported make type"},
		{"Reslice", "unsupported opaque slice"}, {"Index", "unsupported opaque slice"},
		{"Capacity", "unsupported opaque slice"}, {"Copy", "unsupported opaque slice"},
		{"Range", "unsupported opaque slice"},
	} {
		t.Run(tc.fn, func(t *testing.T) {
			_, err := lower.Func(pkg, pkg.Pkg.Scope().Lookup(tc.fn).(*types.Func), lower.ModeFunction)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got %v, want %q", err, tc.want)
			}
		})
	}
	if _, err := lower.Func(pkg, pkg.Pkg.Scope().Lookup("Length").(*types.Func), lower.ModeFunction); err != nil {
		t.Fatal(err)
	}
}
