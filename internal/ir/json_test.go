package ir

import (
	"bytes"
	"encoding/json"
	"flag"
	"math/big"
	"os"
	"testing"
)

var update = flag.Bool("update", false, "rewrite the program golden")

func TestProgramGolden(t *testing.T) {
	const path = "testdata/program.golden.json"
	data, err := json.MarshalIndent(goldenProgram(), "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	data = append(data, '\n')
	if *update {
		if err := os.WriteFile(path, data, 0644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(data, want) {
		t.Fatal("Program JSON differs from testdata/program.golden.json")
	}
}

func goldenProgram() Program {
	span := Span{File: 1, Start: 17, End: 29, Line: 2, Col: 5}
	spec := SpecPath{Spec: "wide", Field: "postconditions[0]"}
	truth := Const{Type: 1, Bool: true}
	wide := new(big.Int).Lsh(big.NewInt(1), 65)
	field := FieldOf{Base: Global{Global: 0}, Field: 0}
	elem := Index{Base: field, Index: Const{Type: 0, Int: big.NewInt(0)}}
	return Program{
		Version: Version, Files: []File{{Path: "init.go"}, {Path: "wide.go"}},
		Types: []Type{
			IntType{Bits: 128, Signed: true}, BoolType{}, ArrayType{Len: 2, Elem: 0},
			SliceType{Elem: 0}, MapType{Key: 0, Elem: 1}, StructType{Fields: []Field{{Name: "items", Type: 2}}},
			PointerType{Elem: 0}, InterfaceType{Implementors: []TypeID{8}},
			NamedType{Name: "Wide", Underlying: 0, Methods: []FuncID{}}, ExternalType{Name: "hash.Hash"},
		},
		Globals: []GlobalDecl{{Name: "g", Type: 5, Span: span}}, GlobalInit: 0,
		Funcs: []Func{
			{Name: "global_init"},
			{Name: "wide", Params: []LocalID{}, Results: []TypeID{}, Locals: []LocalDecl{{Name: "x", Type: 0}},
				Values: []TypeID{0, 6, 6, 0, 1, 1}, Labels: 1, Body: Block{
					Assign{Origin: Origin{Stmt: 0, Span: &span}, Dst: Local{Local: 0}, Src: Const{Type: 0, Int: wide}},
					Load{Origin: Origin{Stmt: 1}, Dst: 0, Src: Local{Local: 0}},
					AddrOf{Origin: Origin{Stmt: 2}, Dst: 1, Src: elem},
					New{Origin: Origin{Stmt: 3}, Dst: 2, Type: 0},
					Assign{Origin: Origin{Stmt: 4}, Dst: Deref{Ptr: Value{ID: 2}}, Src: Value{ID: 0}},
					Eval{Origin: Origin{Stmt: 5}, Dst: 3, Op: OpNeg, Args: []Operand{Value{ID: 0}}, Type: 0},
					Choose{Origin: Origin{Stmt: 6}, Dst: 4},
					Assume{Origin: Origin{Stmt: 7}, Cond: Value{ID: 4}},
					Raw{Origin: Origin{Stmt: 8}, Dst: 5, Text: "b", Binds: []Bind{{Role: BindPost, Referenced: true, Name: "b", Val: Value{ID: 4}}}},
					Assert{Origin: Origin{Stmt: 9, Spec: &spec}, Cond: Value{ID: 5}},
					Loop{Origin: Origin{Stmt: 10}, Head: Block{}, Cond: truth, Body: Block{
						If{Origin: Origin{Stmt: 11}, Cond: Value{ID: 4},
							Then: Block{Break{Origin{Stmt: 12}}}, Else: Block{Continue{Origin{Stmt: 13}}}},
					}, Post: Block{}},
					Trap{Origin: Origin{Stmt: 14}, Kind: TrapBounds, Cond: Const{Type: 1}},
					Call{Origin: Origin{Stmt: 15}, Callee: Callee{Kind: CalleeFunc, Func: 0}, Dsts: []ValueID{}, Args: []Operand{}},
					Jump{Origin: Origin{Stmt: 16}, Target: 0},
					Label{Origin: Origin{Stmt: 17}, Target: 0},
					Return{Origin: Origin{Stmt: 18}, Vals: []Operand{}},
				}},
		},
		Specs: []Spec{{ID: "wide", Description: "check wide integers", Harness: 1, Expect: "unsat", CheckSafety: true,
			LoopFuel: 2, FuncLoopFuel: map[FuncID]int{1: 3}}},
	}
}
