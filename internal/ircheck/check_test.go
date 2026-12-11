package ircheck_test

import (
	"math/big"
	"testing"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/ircheck"
	"github.com/notJoon/tminus/internal/lower"
)

func validDraft() *lower.CoreDraft {
	return &lower.CoreDraft{
		Program: ir.Program{
			Files: []ir.File{{Path: "exchange.go"}},
			Types: []ir.Type{
				ir.IntType{Bits: 64, Signed: true},
				ir.BoolType{},
			},
			GlobalInit: 0,
			Funcs: []ir.Func{
				{Name: "global_init"},
				{
					Name:    "Exchange",
					Params:  []ir.LocalID{},
					Results: []ir.TypeID{0},
					Locals:  []ir.LocalDecl{{Name: "a", Type: 0}},
					Values:  []ir.TypeID{0, 0},
					Body: ir.Block{
						ir.Assign{Origin: ir.Origin{Stmt: 0}, Dst: ir.Local{Local: 0}, Src: ir.Const{Type: 0, Int: big.NewInt(7)}},
						ir.Load{Origin: ir.Origin{Stmt: 1}, Dst: 0, Src: ir.Local{Local: 0}},
						ir.Eval{Origin: ir.Origin{Stmt: 2}, Dst: 1, Op: ir.OpAdd, Args: []ir.Operand{ir.Value{ID: 0}, ir.Const{Type: 0, Int: big.NewInt(0)}}, Type: 0},
						ir.Return{Origin: ir.Origin{Stmt: 3}, Vals: []ir.Operand{ir.Value{ID: 1}}},
					},
				},
				{
					Name:    "Exchange_correct",
					Params:  []ir.LocalID{},
					Results: []ir.TypeID{},
					Values:  []ir.TypeID{0, 1},
					Body: ir.Block{
						ir.Call{Origin: ir.Origin{Stmt: 0}, Dsts: []ir.ValueID{0}, Callee: ir.Callee{Kind: ir.CalleeFunc, Func: 1}},
						ir.Raw{Origin: ir.Origin{Stmt: 1}, Dst: 1, Text: "(= post_r 7)", Binds: []ir.Bind{{Name: "post_r", Val: ir.Value{ID: 0}}}},
						ir.Assert{Origin: ir.Origin{Stmt: 2}, Cond: ir.Value{ID: 1}},
					},
				},
			},
			Specs: []ir.Spec{{
				ID:          "Exchange_correct",
				Harness:     2,
				Expect:      "unsat",
				CheckSafety: true,
				LoopFuel:    34,
			}},
		},
	}
}

func TestCheckAcceptsValidDraft(t *testing.T) {
	checked, err := ircheck.Check(validDraft())
	if err != nil {
		t.Fatalf("Check failed on valid draft: %v", err)
	}
	data, err := checked.MarshalJSON()
	if err != nil || len(data) == 0 {
		t.Fatalf("MarshalJSON failed: %v", err)
	}
}

func TestCheckRejectsBrokenIR(t *testing.T) {
	t.Run("use_before_def", func(t *testing.T) {
		d := validDraft()
		d.Funcs[1].Body = ir.Block{
			ir.Return{Origin: ir.Origin{Stmt: 0}, Vals: []ir.Operand{ir.Value{ID: 0}}},
		}
		if _, err := ircheck.Check(d); err == nil {
			t.Fatal("expected use-before-def to fail")
		}
	})

	t.Run("out_of_range_id", func(t *testing.T) {
		d := validDraft()
		d.Funcs[1].Body[0] = ir.Assign{
			Origin: ir.Origin{Stmt: 0},
			Dst:    ir.Local{Local: 99},
			Src:    ir.Const{Type: 0, Int: big.NewInt(1)},
		}
		if _, err := ircheck.Check(d); err == nil {
			t.Fatal("expected out-of-range LocalID to fail")
		}
	})

	t.Run("type_mismatch", func(t *testing.T) {
		d := validDraft()
		d.Funcs[1].Body[2] = ir.Eval{
			Origin: ir.Origin{Stmt: 2},
			Dst:    1,
			Op:     ir.OpAdd,
			Args:   []ir.Operand{ir.Value{ID: 0}, ir.Const{Type: 1, Bool: true}},
			Type:   0,
		}
		if _, err := ircheck.Check(d); err == nil {
			t.Fatal("expected Eval operand type mismatch to fail")
		}
	})

	t.Run("distinct_struct_types", func(t *testing.T) {
		d := validDraft()
		d.Types = append(d.Types,
			ir.StructType{Fields: []ir.Field{{Name: "x", Type: 0}}},
			ir.StructType{Fields: []ir.Field{{Name: "x", Type: 0}}},
		)
		d.Funcs[1].Locals = append(d.Funcs[1].Locals, ir.LocalDecl{Name: "s", Type: 2})
		d.Funcs[1].Values = append(d.Funcs[1].Values, 3)
		d.Funcs[1].Body = ir.Block{
			ir.Load{Origin: ir.Origin{Stmt: 0}, Dst: 2, Src: ir.Local{Local: 1}},
			ir.Assign{Origin: ir.Origin{Stmt: 1}, Dst: ir.Local{Local: 1}, Src: ir.Value{ID: 2}},
		}
		if _, err := ircheck.Check(d); err == nil {
			t.Fatal("expected distinct struct types to mismatch")
		}
	})

	t.Run("non_bool_assert", func(t *testing.T) {
		d := validDraft()
		d.Funcs[2].Body[2] = ir.Assert{
			Origin: ir.Origin{Stmt: 2},
			Cond:   ir.Value{ID: 0},
		}
		if _, err := ircheck.Check(d); err == nil {
			t.Fatal("expected non-bool Assert condition to fail")
		}
	})

	t.Run("call_arity_mismatch", func(t *testing.T) {
		d := validDraft()
		d.Funcs[2].Body[0] = ir.Call{
			Origin: ir.Origin{Stmt: 0},
			Dsts:   []ir.ValueID{},
			Callee: ir.Callee{Kind: ir.CalleeFunc, Func: 1},
		}
		if _, err := ircheck.Check(d); err == nil {
			t.Fatal("expected Call result arity mismatch to fail")
		}
	})
}
