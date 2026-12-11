package ircheck

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"math/big"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/internal/lower"
)

// Check validates ID ranges, def-before-use, types, calls, and assertions.
func Check(draft *lower.CoreDraft) (*CheckedProgram, error) {
	if draft == nil {
		return nil, errors.New("nil CoreDraft")
	}
	prog := cloneProgram(&draft.Program)
	prog.Version = ir.Version

	if err := checkProgram(&prog); err != nil {
		return nil, err
	}
	return &CheckedProgram{prog: prog}, nil
}

// MarshalJSON encodes the validated IR program.
func (c *CheckedProgram) MarshalJSON() ([]byte, error) {
	return json.Marshal(c.prog)
}

// WriteJSON writes indented CheckedProgram JSON followed by a newline.
func (c *CheckedProgram) WriteJSON(w io.Writer) error {
	data, err := json.MarshalIndent(c.prog, "", "  ")
	if err != nil {
		return err
	}
	data = append(data, '\n')
	_, err = w.Write(data)
	return err
}

func checkProgram(p *ir.Program) error {
	for i, ty := range p.Types {
		if ty == nil {
			return fmt.Errorf("types[%d]: nil type", i)
		}
		if it, ok := ty.(ir.IntType); ok && it.Bits <= 0 {
			return fmt.Errorf("types[%d]: invalid int bit width %d", i, it.Bits)
		}
	}

	if !validFuncID(p, p.GlobalInit) {
		return fmt.Errorf("global_init FuncID %d out of range", p.GlobalInit)
	}
	for i, fid := range p.InitFuncs {
		if !validFuncID(p, fid) {
			return fmt.Errorf("init_funcs[%d]: FuncID %d out of range", i, fid)
		}
	}
	for i, g := range p.Globals {
		if !validTypeID(p, g.Type) {
			return fmt.Errorf("globals[%d]: TypeID %d out of range", i, g.Type)
		}
		if err := checkSpan(p, &g.Span); err != nil {
			return fmt.Errorf("globals[%d]: %w", i, err)
		}
	}

	for i := range p.Funcs {
		if err := checkFunc(p, ir.FuncID(i), &p.Funcs[i]); err != nil {
			return err
		}
	}

	for i, h := range p.Specs {
		if !validFuncID(p, h.Harness) {
			return fmt.Errorf("specs[%d] (%s): harness FuncID %d out of range", i, h.ID, h.Harness)
		}
		if h.Expect != "sat" && h.Expect != "unsat" {
			return fmt.Errorf("specs[%d] (%s): invalid expect %q", i, h.ID, h.Expect)
		}
		for fid := range h.FuncLoopFuel {
			if !validFuncID(p, fid) {
				return fmt.Errorf("specs[%d] (%s): func_loop_fuel FuncID %d out of range", i, h.ID, fid)
			}
		}
	}
	return nil
}

func checkFunc(p *ir.Program, fid ir.FuncID, fn *ir.Func) error {
	if err := checkSpan(p, fn.Span); err != nil {
		return fmt.Errorf("func %d (%s): %w", fid, fn.Name, err)
	}
	for i, loc := range fn.Locals {
		if !validTypeID(p, loc.Type) {
			return fmt.Errorf("func %s locals[%d]: TypeID %d out of range", fn.Name, i, loc.Type)
		}
		if err := checkSpan(p, loc.Span); err != nil {
			return fmt.Errorf("func %s locals[%d]: %w", fn.Name, i, err)
		}
	}
	seenParam := make(map[ir.LocalID]bool, len(fn.Params))
	for i, pid := range fn.Params {
		if int(pid) < 0 || int(pid) >= len(fn.Locals) {
			return fmt.Errorf("func %s params[%d]: LocalID %d out of range", fn.Name, i, pid)
		}
		if seenParam[pid] {
			return fmt.Errorf("func %s params[%d]: duplicate LocalID %d", fn.Name, i, pid)
		}
		seenParam[pid] = true
	}
	for i, rty := range fn.Results {
		if !validTypeID(p, rty) {
			return fmt.Errorf("func %s results[%d]: TypeID %d out of range", fn.Name, i, rty)
		}
	}
	for i, vty := range fn.Values {
		if !validTypeID(p, vty) {
			return fmt.Errorf("func %s values[%d]: TypeID %d out of range", fn.Name, i, vty)
		}
	}

	fc := &funcChecker{
		prog:    p,
		fn:      fn,
		defined: make([]bool, len(fn.Values)),
	}
	for i, stmt := range fn.Body {
		if stmt == nil {
			return fmt.Errorf("func %s body[%d]: nil statement", fn.Name, i)
		}
		if err := fc.checkStmt(stmt); err != nil {
			return fmt.Errorf("func %s body[%d]: %w", fn.Name, i, err)
		}
	}
	return nil
}

type funcChecker struct {
	prog    *ir.Program
	fn      *ir.Func
	defined []bool
}

func (fc *funcChecker) defineValue(v ir.ValueID) (ir.TypeID, error) {
	if int(v) < 0 || int(v) >= len(fc.fn.Values) {
		return 0, fmt.Errorf("ValueID %d out of range", v)
	}
	if fc.defined[v] {
		return 0, fmt.Errorf("ValueID %d defined more than once", v)
	}
	fc.defined[v] = true
	return fc.fn.Values[v], nil
}

func (fc *funcChecker) operandType(op ir.Operand) (ir.TypeID, error) {
	switch v := op.(type) {
	case ir.Value:
		if int(v.ID) < 0 || int(v.ID) >= len(fc.fn.Values) {
			return 0, fmt.Errorf("ValueID %d out of range", v.ID)
		}
		if !fc.defined[v.ID] {
			return 0, fmt.Errorf("ValueID %d used before definition", v.ID)
		}
		return fc.fn.Values[v.ID], nil
	case ir.Const:
		if !validTypeID(fc.prog, v.Type) {
			return 0, fmt.Errorf("Const TypeID %d out of range", v.Type)
		}
		switch fc.prog.Types[v.Type].(type) {
		case ir.IntType:
			if v.Bool {
				return 0, errors.New("bool literal on int Const")
			}
		case ir.BoolType:
			if v.Int != nil {
				return 0, errors.New("int literal on bool Const")
			}
		}
		return v.Type, nil
	default:
		return 0, fmt.Errorf("unsupported operand %T", op)
	}
}

func (fc *funcChecker) placeType(pl ir.Place) (ir.TypeID, error) {
	switch p := pl.(type) {
	case ir.Local:
		if int(p.Local) < 0 || int(p.Local) >= len(fc.fn.Locals) {
			return 0, fmt.Errorf("LocalID %d out of range", p.Local)
		}
		return fc.fn.Locals[p.Local].Type, nil
	case ir.Global:
		if int(p.Global) < 0 || int(p.Global) >= len(fc.prog.Globals) {
			return 0, fmt.Errorf("GlobalID %d out of range", p.Global)
		}
		return fc.prog.Globals[p.Global].Type, nil
	default:
		return 0, fmt.Errorf("unsupported place %T", pl)
	}
}

func (fc *funcChecker) checkStmt(stmt ir.Stmt) error {
	switch s := stmt.(type) {
	case ir.Assign:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		dstTy, err := fc.placeType(s.Dst)
		if err != nil {
			return err
		}
		srcTy, err := fc.operandType(s.Src)
		if err != nil {
			return err
		}
		if !sameType(fc.prog, dstTy, srcTy) {
			return fmt.Errorf("assign type mismatch: dst=%d src=%d", dstTy, srcTy)
		}
		return nil

	case ir.Load:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		srcTy, err := fc.placeType(s.Src)
		if err != nil {
			return err
		}
		dstTy, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}
		if !sameType(fc.prog, dstTy, srcTy) {
			return fmt.Errorf("load type mismatch: dst=%d src=%d", dstTy, srcTy)
		}
		return nil

	case ir.Eval:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		if !validTypeID(fc.prog, s.Type) {
			return fmt.Errorf("eval TypeID %d out of range", s.Type)
		}
		argTys := make([]ir.TypeID, len(s.Args))
		for i, arg := range s.Args {
			ty, err := fc.operandType(arg)
			if err != nil {
				return err
			}
			argTys[i] = ty
		}
		dstTy, err := fc.defineValue(s.Dst)
		if err != nil {
			return err
		}
		if !sameType(fc.prog, dstTy, s.Type) {
			return fmt.Errorf("eval result type %d does not match Dst type %d", s.Type, dstTy)
		}
		return fc.checkEvalOp(s.Op, argTys, dstTy)

	case ir.Call:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		if s.Callee.Kind != ir.CalleeFunc {
			return fmt.Errorf("unsupported callee kind %q", s.Callee.Kind)
		}
		if !validFuncID(fc.prog, s.Callee.Func) {
			return fmt.Errorf("call FuncID %d out of range", s.Callee.Func)
		}
		target := &fc.prog.Funcs[s.Callee.Func]
		if len(s.Args) != len(target.Params) {
			return fmt.Errorf("call to %s: got %d args, want %d", target.Name, len(s.Args), len(target.Params))
		}
		for i, arg := range s.Args {
			argTy, err := fc.operandType(arg)
			if err != nil {
				return err
			}
			paramLoc := target.Params[i]
			if int(paramLoc) < 0 || int(paramLoc) >= len(target.Locals) {
				return fmt.Errorf("callee %s param[%d] LocalID %d out of range", target.Name, i, paramLoc)
			}
			wantTy := target.Locals[paramLoc].Type
			if !sameType(fc.prog, argTy, wantTy) {
				return fmt.Errorf("call to %s arg[%d]: type %d != %d", target.Name, i, argTy, wantTy)
			}
		}
		if len(s.Dsts) != len(target.Results) {
			return fmt.Errorf("call to %s: got %d dsts, want %d", target.Name, len(s.Dsts), len(target.Results))
		}
		for i, dst := range s.Dsts {
			dstTy, err := fc.defineValue(dst)
			if err != nil {
				return err
			}
			if !sameType(fc.prog, dstTy, target.Results[i]) {
				return fmt.Errorf("call to %s dst[%d]: type %d != %d", target.Name, i, dstTy, target.Results[i])
			}
		}
		return nil

	case ir.Raw:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		for i, b := range s.Binds {
			if b.Name == "" {
				return fmt.Errorf("raw bind[%d]: empty name", i)
			}
			if _, err := fc.operandType(b.Val); err != nil {
				return err
			}
		}
		_, err := fc.defineValue(s.Dst)
		return err

	case ir.Assert:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		condTy, err := fc.operandType(s.Cond)
		if err != nil {
			return err
		}
		if !isBoolType(fc.prog, condTy) {
			return fmt.Errorf("assert condition must be bool, got TypeID %d", condTy)
		}
		return nil

	case ir.Assume:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		condTy, err := fc.operandType(s.Cond)
		if err != nil {
			return err
		}
		if !isBoolType(fc.prog, condTy) {
			return fmt.Errorf("assume condition must be bool, got TypeID %d", condTy)
		}
		return nil

	case ir.Return:
		if err := checkSpan(fc.prog, s.Span); err != nil {
			return err
		}
		if len(s.Vals) != len(fc.fn.Results) {
			return fmt.Errorf("return has %d values, want %d", len(s.Vals), len(fc.fn.Results))
		}
		for i, val := range s.Vals {
			valTy, err := fc.operandType(val)
			if err != nil {
				return err
			}
			if !sameType(fc.prog, valTy, fc.fn.Results[i]) {
				return fmt.Errorf("return[%d] type %d != %d", i, valTy, fc.fn.Results[i])
			}
		}
		return nil

	default:
		return fmt.Errorf("unsupported statement %T", stmt)
	}
}

func (fc *funcChecker) checkEvalOp(op ir.Op, args []ir.TypeID, dst ir.TypeID) error {
	switch op {
	case ir.OpAdd, ir.OpSub, ir.OpMul:
		if len(args) != 2 {
			return fmt.Errorf("op %s requires 2 operands, got %d", op, len(args))
		}
		if !isIntType(fc.prog, args[0]) || !sameType(fc.prog, args[0], args[1]) || !sameType(fc.prog, args[0], dst) {
			return fmt.Errorf("op %s requires matching integer operand and result types", op)
		}
		return nil

	case ir.OpNeg:
		if len(args) != 1 {
			return fmt.Errorf("op %s requires 1 operand, got %d", op, len(args))
		}
		if !isIntType(fc.prog, args[0]) || !sameType(fc.prog, args[0], dst) {
			return fmt.Errorf("op %s requires matching integer operand and result type", op)
		}
		return nil

	case ir.OpEq, ir.OpNe:
		if len(args) != 2 {
			return fmt.Errorf("op %s requires 2 operands, got %d", op, len(args))
		}
		if !sameType(fc.prog, args[0], args[1]) || !isBoolType(fc.prog, dst) {
			return fmt.Errorf("op %s requires matching operand types and bool result", op)
		}
		return nil

	case ir.OpLt, ir.OpLe, ir.OpGt, ir.OpGe:
		if len(args) != 2 {
			return fmt.Errorf("op %s requires 2 operands, got %d", op, len(args))
		}
		if !isIntType(fc.prog, args[0]) || !sameType(fc.prog, args[0], args[1]) || !isBoolType(fc.prog, dst) {
			return fmt.Errorf("op %s requires matching integer operands and bool result", op)
		}
		return nil

	case ir.OpNot:
		if len(args) != 1 {
			return fmt.Errorf("op %s requires 1 operand, got %d", op, len(args))
		}
		if !isBoolType(fc.prog, args[0]) || !isBoolType(fc.prog, dst) {
			return fmt.Errorf("op %s requires bool operand and result", op)
		}
		return nil

	default:
		return fmt.Errorf("unsupported eval op %q", op)
	}
}

func validTypeID(p *ir.Program, id ir.TypeID) bool {
	return int(id) >= 0 && int(id) < len(p.Types)
}

func validFuncID(p *ir.Program, id ir.FuncID) bool {
	return int(id) >= 0 && int(id) < len(p.Funcs)
}

func isBoolType(p *ir.Program, id ir.TypeID) bool {
	if !validTypeID(p, id) {
		return false
	}
	_, ok := p.Types[id].(ir.BoolType)
	return ok
}

func isIntType(p *ir.Program, id ir.TypeID) bool {
	if !validTypeID(p, id) {
		return false
	}
	_, ok := p.Types[id].(ir.IntType)
	return ok
}

func sameType(p *ir.Program, a, b ir.TypeID) bool {
	if !validTypeID(p, a) || !validTypeID(p, b) {
		return false
	}
	if a == b {
		return true
	}
	// Only scalar types compare structurally. Interface == on struct, named
	// or interface types panics because their fields hold slices.
	switch ta := p.Types[a].(type) {
	case ir.IntType:
		tb, ok := p.Types[b].(ir.IntType)
		return ok && ta == tb
	case ir.BoolType:
		_, ok := p.Types[b].(ir.BoolType)
		return ok
	}
	return false
}

func checkSpan(p *ir.Program, sp *ir.Span) error {
	if sp == nil {
		return nil
	}
	if int(sp.File) < 0 || int(sp.File) >= len(p.Files) {
		return fmt.Errorf("Span FileID %d out of range", sp.File)
	}
	if sp.Start < 0 || sp.End < sp.Start {
		return fmt.Errorf("invalid Span offsets [%d, %d]", sp.Start, sp.End)
	}
	return nil
}

func cloneProgram(src *ir.Program) ir.Program {
	out := *src
	out.Files = slices.Clone(src.Files)
	out.Types = slices.Clone(src.Types)
	out.Globals = slices.Clone(src.Globals)
	out.InitFuncs = slices.Clone(src.InitFuncs)

	if src.Funcs != nil {
		out.Funcs = make([]ir.Func, len(src.Funcs))
		for i, fn := range src.Funcs {
			cf := fn
			cf.Params = slices.Clone(fn.Params)
			cf.Results = slices.Clone(fn.Results)
			cf.Locals = slices.Clone(fn.Locals)
			cf.Values = slices.Clone(fn.Values)
			cf.Body = cloneBlock(fn.Body)
			if fn.Span != nil {
				sp := *fn.Span
				cf.Span = &sp
			}
			out.Funcs[i] = cf
		}
	}

	if src.Specs != nil {
		out.Specs = make([]ir.Spec, len(src.Specs))
		for i, h := range src.Specs {
			ch := h
			if h.FuncLoopFuel != nil {
				ch.FuncLoopFuel = maps.Clone(h.FuncLoopFuel)
			}
			ch.SMTDefs = slices.Clone(h.SMTDefs)
			out.Specs[i] = ch
		}
	}
	return out
}

func cloneBlock(b ir.Block) ir.Block {
	if b == nil {
		return nil
	}
	out := make(ir.Block, len(b))
	for i, st := range b {
		switch s := st.(type) {
		case ir.Eval:
			s.Args = slices.Clone(s.Args)
			out[i] = s
		case ir.Call:
			s.Dsts = slices.Clone(s.Dsts)
			s.Args = slices.Clone(s.Args)
			out[i] = s
		case ir.Raw:
			s.Binds = slices.Clone(s.Binds)
			out[i] = s
		case ir.Return:
			s.Vals = slices.Clone(s.Vals)
			out[i] = s
		case ir.Assign:
			if c, ok := s.Src.(ir.Const); ok && c.Int != nil {
				c.Int = new(big.Int).Set(c.Int)
				s.Src = c
			}
			out[i] = s
		default:
			out[i] = st
		}
	}
	return out
}
