package ircheck_test

import (
	"math/big"
	"strings"
	"testing"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
)

func validDraft() *ir.Program {
	return &ir.Program{
		Files: []ir.File{{Path: "quotient.go"}},
		Types: []ir.Type{
			ir.IntType{Bits: 64, Signed: true},
			ir.BoolType{},
		},
		GlobalInit: 0,
		Funcs: []ir.Func{
			{Name: "global_init"},
			{
				Name:    "Quotient",
				Params:  []ir.LocalID{0},
				Results: []ir.TypeID{0},
				Locals:  []ir.LocalDecl{{Name: "d", Type: 0}},
				Values:  []ir.TypeID{0, 1, 0},
				Body: ir.Block{
					ir.Load{Origin: ir.Origin{Stmt: 0}, Dst: 0, Src: ir.Local{Local: 0}},
					ir.Eval{Origin: ir.Origin{Stmt: 1}, Dst: 1, Op: ir.OpEq, Args: []ir.Operand{ir.Value{ID: 0}, ir.Const{Type: 0, Int: big.NewInt(0)}}, Type: 1},
					ir.Trap{Origin: ir.Origin{Stmt: 2}, Kind: ir.TrapDivZero, Cond: ir.Value{ID: 1}},
					ir.Eval{Origin: ir.Origin{Stmt: 3}, Dst: 2, Op: ir.OpQuo, Args: []ir.Operand{ir.Const{Type: 0, Int: big.NewInt(12)}, ir.Value{ID: 0}}, Type: 0},
					ir.Return{Origin: ir.Origin{Stmt: 4}, Vals: []ir.Operand{ir.Value{ID: 2}}},
				},
			},
			{
				Name:    "Quotient_d3_is_4",
				Params:  []ir.LocalID{},
				Results: []ir.TypeID{},
				Locals:  []ir.LocalDecl{{Name: "d", Type: 0}},
				Values:  []ir.TypeID{0, 1, 0, 0, 1},
				Body: ir.Block{
					ir.Choose{Origin: ir.Origin{Stmt: 0}, Dst: 0},
					ir.Assign{Origin: ir.Origin{Stmt: 1}, Dst: ir.Local{Local: 0}, Src: ir.Value{ID: 0}},
					ir.Raw{Origin: ir.Origin{Stmt: 2}, Dst: 1, Text: "(= pre_d 3)", Binds: []ir.Bind{{Role: ir.BindPre, Referenced: true, Name: "pre_d", Val: ir.Value{ID: 0}}}},
					ir.Assume{Origin: ir.Origin{Stmt: 3}, Cond: ir.Value{ID: 1}},
					ir.Load{Origin: ir.Origin{Stmt: 4}, Dst: 2, Src: ir.Local{Local: 0}},
					ir.Call{Origin: ir.Origin{Stmt: 5}, Dsts: []ir.ValueID{3}, Callee: ir.Callee{Kind: ir.CalleeFunc, Func: 1}, Args: []ir.Operand{ir.Value{ID: 2}}},
					ir.Raw{Origin: ir.Origin{Stmt: 6}, Dst: 4, Text: "(= post_r 4)", Binds: []ir.Bind{{Role: ir.BindPost, Referenced: true, Name: "post_r", Val: ir.Value{ID: 3}}}},
					ir.Assert{Origin: ir.Origin{Stmt: 7}, Cond: ir.Value{ID: 4}},
				},
			},
		},
		Specs: []ir.Spec{{
			ID:          "Quotient_d3_is_4",
			Harness:     2,
			Expect:      "unsat",
			CheckSafety: true,
			LoopFuel:    34,
		}},
	}
}

func TestCheckAcceptsValidDraft(t *testing.T) {
	checked, err := ircheck.Validate(validDraft())
	if err != nil {
		t.Fatalf("Check failed on valid draft: %v", err)
	}
	data, err := checked.MarshalJSON()
	if err != nil || len(data) == 0 {
		t.Fatalf("MarshalJSON failed: %v", err)
	}
}

func TestCheckRejectsBrokenIR(t *testing.T) {
	cases := []struct {
		name   string
		mutate func(d *ir.Program)
	}{
		{"stale_version", func(d *ir.Program) { d.Version = 3 }},
		{"unknown_intrinsic", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Call{Callee: ir.Callee{Kind: ir.CalleeIntrinsic, Name: "bits.RotateLeft64"}, Dsts: []ir.ValueID{0}}
		}},
		{"intrinsic_arity", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Call{Callee: ir.Callee{Kind: ir.CalleeIntrinsic, Name: "bits.Add64"}, Dsts: []ir.ValueID{0}}
		}},
		{"intrinsic_signed_arg", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Call{Callee: ir.Callee{Kind: ir.CalleeIntrinsic, Name: "bits.Len64"}, Args: []ir.Operand{ir.Const{Type: 0}}, Dsts: []ir.ValueID{0}}
		}},
		{"bool_shift", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Eval{Op: ir.OpShr, Type: 0, Dst: 0, Args: []ir.Operand{ir.Const{Type: 0}, ir.Const{Type: 1}}}
		}},
		{"branch_only_value", func(d *ir.Program) {
			f := &d.Funcs[1]
			f.Body[0] = ir.If{Cond: ir.Const{Type: 1}, Then: ir.Block{f.Body[0]}}
		}},
		{"missing_label", func(d *ir.Program) { d.Funcs[1].Labels = 1; d.Funcs[1].Body = ir.Block{ir.Jump{}} }},
		{"backward_jump", func(d *ir.Program) { d.Funcs[1].Labels = 1; d.Funcs[1].Body = ir.Block{ir.Label{}, ir.Jump{}} }},
		{"jump_into_branch", func(d *ir.Program) {
			d.Funcs[1].Labels = 1
			d.Funcs[1].Body = ir.Block{ir.Jump{}, ir.If{Cond: ir.Const{Type: 1}, Then: ir.Block{ir.Label{}}}}
		}},
		{"jump_skips_value", func(d *ir.Program) {
			f := &d.Funcs[1]
			f.Labels = 1
			f.Body = append(ir.Block{ir.Jump{}, f.Body[0], ir.Label{}}, f.Body[1:]...)
		}},
		{"break_outside_loop", func(d *ir.Program) { d.Funcs[1].Body = ir.Block{ir.Break{}} }},
		{"array_elem", func(d *ir.Program) { d.Types = append(d.Types, ir.ArrayType{Elem: 90}) }},
		{"named_method", func(d *ir.Program) {
			d.Types = append(d.Types, ir.NamedType{Underlying: 0, Methods: []ir.FuncID{1}})
		}},
		{"receiver", func(d *ir.Program) { d.Funcs[1].Recv = &ir.Receiver{Type: 0, Ptr: true} }},
		{"new_dst", func(d *ir.Program) { d.Funcs[1].Body[0] = ir.New{Dst: 0, Type: 0} }},
		{"deref_int", func(d *ir.Program) { d.Funcs[1].Body[0] = ir.Load{Dst: 0, Src: ir.Deref{Ptr: ir.Const{Type: 0}}} }},
		{"index_int", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Load{Dst: 0, Src: ir.Index{Base: ir.Local{Local: 0}, Index: ir.Const{Type: 0}}}
		}},
		{"choose_outside_harness", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Choose{Dst: 0}
		}},
		{"assume_outside_harness", func(d *ir.Program) {
			d.Funcs[1].Body[2] = ir.Assume{Cond: ir.Value{ID: 1}}
		}},
		{"use_before_def", func(d *ir.Program) {
			d.Funcs[1].Body = ir.Block{
				ir.Return{Origin: ir.Origin{Stmt: 0}, Vals: []ir.Operand{ir.Value{ID: 0}}},
			}
		}},
		{"out_of_range_local", func(d *ir.Program) {
			d.Funcs[1].Body[0] = ir.Assign{
				Origin: ir.Origin{Stmt: 0},
				Dst:    ir.Local{Local: 99},
				Src:    ir.Const{Type: 0, Int: big.NewInt(1)},
			}
		}},
		{"type_mismatch", func(d *ir.Program) {
			d.Funcs[1].Body[3] = ir.Eval{
				Origin: ir.Origin{Stmt: 3},
				Dst:    2,
				Op:     ir.OpAdd,
				Args:   []ir.Operand{ir.Value{ID: 0}, ir.Const{Type: 1, Bool: true}},
				Type:   0,
			}
		}},
		{"distinct_struct_types", func(d *ir.Program) {
			d.Types = append(d.Types,
				ir.StructType{Fields: []ir.Field{{Name: "x", Type: 0}}},
				ir.StructType{Fields: []ir.Field{{Name: "x", Type: 0}}},
			)
			d.Funcs[1].Locals = append(d.Funcs[1].Locals, ir.LocalDecl{Name: "s", Type: 2})
			d.Funcs[1].Values = append(d.Funcs[1].Values, 3)
			d.Funcs[1].Body = ir.Block{
				ir.Load{Origin: ir.Origin{Stmt: 0}, Dst: 3, Src: ir.Local{Local: 1}},
				ir.Assign{Origin: ir.Origin{Stmt: 1}, Dst: ir.Local{Local: 1}, Src: ir.Value{ID: 3}},
			}
		}},
		{"non_bool_cond", func(d *ir.Program) {
			d.Funcs[2].Body[7] = ir.Assert{Origin: ir.Origin{Stmt: 7}, Cond: ir.Value{ID: 3}}
		}},
		{"unknown_trap_kind", func(d *ir.Program) {
			d.Funcs[1].Body[2] = ir.Trap{
				Origin: ir.Origin{Stmt: 2},
				Kind:   ir.TrapKind("bogus"),
				Cond:   ir.Value{ID: 1},
			}
		}},
		{"out_of_range_value_def", func(d *ir.Program) {
			d.Funcs[2].Body[0] = ir.Choose{Origin: ir.Origin{Stmt: 0}, Dst: 99}
		}},
		{"call_arity_mismatch", func(d *ir.Program) {
			d.Funcs[2].Body[5] = ir.Call{
				Origin: ir.Origin{Stmt: 5},
				Dsts:   []ir.ValueID{3},
				Callee: ir.Callee{Kind: ir.CalleeFunc, Func: 1},
				Args:   []ir.Operand{},
			}
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			d := validDraft()
			tc.mutate(d)
			if _, err := ircheck.Validate(d); err == nil {
				t.Fatalf("expected %s to fail", tc.name)
			}
		})
	}
}

func TestClosedInterfaceConvert(t *testing.T) {
	d := validDraft()
	d.Types = append(d.Types, ir.InterfaceType{Implementors: []ir.TypeID{1}})
	f := &d.Funcs[1]
	f.Values = append(f.Values, 2)
	f.Body = append(ir.Block{ir.Eval{Op: ir.OpConvert, Dst: 3, Type: 2, Args: []ir.Operand{ir.Const{Type: 0}}}}, f.Body...)
	_, err := ircheck.Validate(d)
	if err == nil || !strings.Contains(err.Error(), "func Quotient body[0]: convert: type 0 is not an implementor of interface 2") {
		t.Fatalf("unexpected diagnostic: %v", err)
	}
}

func TestInterfaceCandidatesMustBeConcrete(t *testing.T) {
	for _, tc := range []struct {
		field string
		want  string
		iface ir.InterfaceType
	}{
		{"implementors", "types[2].implementors[0]: type 2 must be concrete", ir.InterfaceType{Implementors: []ir.TypeID{2}}},
		{"out of range", "types[2].implementors[0]: invalid type 99", ir.InterfaceType{Implementors: []ir.TypeID{99}}},
		{"open", "types[2].implementors[0]: type 4 must be concrete", ir.InterfaceType{Open: true, Implementors: []ir.TypeID{4}}},
	} {
		t.Run(tc.field, func(t *testing.T) {
			d := validDraft()
			d.Types = append(d.Types, tc.iface, ir.NamedType{Underlying: 2}, ir.NamedType{Underlying: 3})
			_, err := ircheck.Validate(d)
			if err == nil || err.Error() != tc.want {
				t.Fatalf("unexpected diagnostic: %v", err)
			}
		})
	}
}

func TestInterfaceTypeTestMembership(t *testing.T) {
	for _, op := range []ir.Op{ir.OpTypeIs, ir.OpTypeAssert} {
		for _, tc := range []struct {
			open   bool
			target ir.TypeID
			valid  bool
		}{{false, 0, false}, {false, 1, true}, {true, 0, true}} {
			d := validDraft()
			d.Types = append(d.Types, ir.InterfaceType{Open: tc.open, Implementors: []ir.TypeID{1}})
			f := &d.Funcs[1]
			dst := tc.target
			if op == ir.OpTypeIs {
				dst = 1
			}
			f.Values = append(f.Values, dst)
			f.Body = append(ir.Block{ir.Eval{Op: op, Dst: 3, Type: tc.target, Args: []ir.Operand{ir.Const{Type: 2}}}}, f.Body...)
			_, err := ircheck.Validate(d)
			if tc.valid && err != nil || !tc.valid && (err == nil || !strings.Contains(err.Error(), "func Quotient body[0]") || !strings.Contains(err.Error(), "outside implementors")) {
				t.Errorf("%s %+v: %v", op, tc, err)
			}
		}
	}
}

func TestInterfaceConvertSubset(t *testing.T) {
	for _, tc := range []struct {
		source, target ir.InterfaceType
		valid          bool
	}{
		{ir.InterfaceType{Implementors: []ir.TypeID{1}}, ir.InterfaceType{Implementors: []ir.TypeID{0, 1}}, true},
		{ir.InterfaceType{Implementors: []ir.TypeID{0, 1}}, ir.InterfaceType{Implementors: []ir.TypeID{1}}, false},
		{ir.InterfaceType{Open: true}, ir.InterfaceType{Implementors: []ir.TypeID{1}}, false},
		{ir.InterfaceType{Open: true}, ir.InterfaceType{Open: true}, true},
	} {
		d := validDraft()
		d.Types = append(d.Types, tc.source, tc.target)
		f := &d.Funcs[1]
		f.Values = append(f.Values, 3)
		f.Body = append(ir.Block{ir.Eval{Op: ir.OpConvert, Dst: 3, Type: 3, Args: []ir.Operand{ir.Const{Type: 2}}}}, f.Body...)
		_, err := ircheck.Validate(d)
		if tc.valid && err != nil || !tc.valid && (err == nil || !strings.Contains(err.Error(), "func Quotient body[0]: convert:")) {
			t.Errorf("%+v: %v", tc, err)
		}
	}
}

func TestResultLoopExits(t *testing.T) {
	always := ir.Const{Type: 1, Bool: true}
	for _, tc := range []struct {
		name          string
		body          ir.Block
		missingReturn bool
	}{
		{"continue", ir.Block{ir.Continue{}}, false},
		{"nested break", ir.Block{ir.Loop{Cond: always, Body: ir.Block{ir.Break{}}}}, false},
		{"conditional break", ir.Block{ir.If{Cond: always, Then: ir.Block{ir.Break{}}}}, true},
		{"outward jump", ir.Block{ir.Jump{Target: 0}}, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := validDraft()
			p.Funcs[1].Labels = 1
			p.Funcs[1].Body = ir.Block{ir.Loop{Cond: always, Body: tc.body}, ir.Label{Target: 0}}
			_, err := ircheck.Validate(p)
			if (err != nil) != tc.missingReturn || err != nil && !strings.Contains(err.Error(), "finished without returning") {
				t.Fatalf("unexpected loop check: %v", err)
			}
		})
	}
}

func TestUnwindJumpPastReturnIsRejected(t *testing.T) {
	p := validDraft()
	p.Funcs[1].Labels = 1
	p.Funcs[1].Body = ir.Block{
		ir.Unwind{Body: ir.Block{ir.Jump{Target: 0}}},
		ir.Return{Vals: []ir.Operand{ir.Const{Type: 0, Int: big.NewInt(1)}}},
		ir.Label{Target: 0},
	}
	_, err := ircheck.Validate(p)
	if err == nil || !strings.Contains(err.Error(), "finished without returning") {
		t.Fatalf("expected missing-return error, got %v", err)
	}
}

func TestPointerZeroSizeAndContractBindings(t *testing.T) {
	badPtr := validDraft()
	badPtr.Types = append(badPtr.Types, ir.PointerType{Elem: 0, ZeroSize: true})
	if _, err := ircheck.Validate(badPtr); err == nil || !strings.Contains(err.Error(), "zero_size: expected false") {
		t.Fatalf("expected zero_size mismatch error, got %v", err)
	}

	badZeroArr := validDraft()
	badZeroArr.Types = append(badZeroArr.Types, ir.ArrayType{Len: 0, Elem: 0}, ir.PointerType{Elem: 2, ZeroSize: false})
	if _, err := ircheck.Validate(badZeroArr); err == nil || !strings.Contains(err.Error(), "zero_size: expected true") {
		t.Fatalf("expected zero-array pointer error, got %v", err)
	}

	cid := ir.ContractID(0)
	contractProg := validDraft()
	contractProg.ContractTargets = []string{"EmptyPtr"}
	contractProg.Types = append(contractProg.Types, ir.ArrayType{Len: 0, Elem: 0}, ir.PointerType{Elem: 2, ZeroSize: true})
	contractProg.Funcs[2].Values = append(contractProg.Funcs[2].Values, 3)
	contractProg.Funcs[2].Body = ir.Block{
		ir.Call{
			Dsts:   []ir.ValueID{5},
			Callee: ir.Callee{Kind: ir.CalleeExtern, Name: "EmptyPtr", Contract: &cid},
		},
		ir.Assert{Cond: ir.Const{Type: 1, Bool: true}},
	}
	contractProg.Specs[0].Contracts = map[ir.ContractID][]ir.Predicate{
		cid: {{Text: "(= result0 0)", Symbols: []string{"result0"}}},
	}
	if _, err := ircheck.Validate(contractProg); err == nil || !strings.Contains(err.Error(), "cannot observe pointers to zero-size type") {
		t.Fatalf("expected contract zero-size pointer error, got %v", err)
	}
}

func TestCheckCompositeTypeIDs(t *testing.T) {
	for _, tc := range []struct {
		name string
		ty   ir.Type
	}{
		{"struct_field", ir.StructType{Fields: []ir.Field{{Name: "x", Type: 99}}}},
		{"map_key", ir.MapType{Key: 99, Elem: 0}},
		{"map_elem", ir.MapType{Key: 0, Elem: 99}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d := validDraft()
			d.Types = append(d.Types, tc.ty, ir.PointerType{Elem: 2})
			if _, err := ircheck.Validate(d); err == nil {
				t.Fatal("Validate accepted TypeID 99")
			}
		})
	}
}

func TestCheckNestedFieldWithInvalidType(t *testing.T) {
	d := validDraft()
	d.Types = append(d.Types, ir.StructType{Fields: []ir.Field{{Name: "x", Type: 99}}})
	f := &d.Funcs[1]
	f.Locals = append(f.Locals, ir.LocalDecl{Name: "s", Type: 2})
	field := ir.FieldOf{Base: ir.Local{Local: 1}, Field: 0}
	f.Body = append(ir.Block{ir.Assign{Dst: ir.FieldOf{Base: field, Field: 0}, Src: ir.Const{Type: 0}}}, f.Body...)
	if _, err := ircheck.Validate(d); err == nil {
		t.Fatal("Validate accepted nested field with invalid TypeID")
	}
}

func TestUnsupportedTrap(t *testing.T) {
	for _, tc := range []struct {
		name   string
		mutate func(*ir.Trap)
	}{
		{"valid", func(*ir.Trap) {}},
		{"false", func(s *ir.Trap) { s.Cond = ir.Const{Type: 1} }},
		{"int", func(s *ir.Trap) { s.Cond = ir.Const{Type: 1, Bool: true, Int: big.NewInt(0)} }},
		{"string", func(s *ir.Trap) { s.Cond = ir.Const{Type: 1, Bool: true, StringHex: "00"} }},
		{"file", func(s *ir.Trap) { s.Span.File = 1 }},
		{"value", func(s *ir.Trap) { s.Cond = ir.Value{ID: 1} }},
		{"reason", func(s *ir.Trap) { s.Reason = "" }},
		{"span", func(s *ir.Trap) { s.Span = nil }},
		{"col", func(s *ir.Trap) { s.Span.Col = 0 }},
		{"ordinary", func(s *ir.Trap) { s.Kind = ir.TrapPanic }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d := validDraft()
			s := ir.Trap{Origin: ir.Origin{Stmt: 2, Span: &ir.Span{Line: 1, Col: 1}}, Kind: ir.TrapUnsupported, Cond: ir.Const{Type: 1, Bool: true}, Reason: "external call"}
			tc.mutate(&s)
			f := &d.Funcs[1]
			f.Values = f.Values[:2]
			f.Body = append(f.Body[:2], s)
			_, err := ircheck.Validate(d)
			if (tc.name == "int" || tc.name == "string") && (err == nil || !strings.Contains(err.Error(), "unsupported trap requires literal true")) {
				t.Fatalf("want unsupported trap literal diagnostic, got %v", err)
			}
			if (err == nil) != (tc.name == "valid") {
				t.Fatalf("unexpected validation result: %v", err)
			}
		})
	}
}
