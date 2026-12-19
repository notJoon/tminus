package ircheck

import (
	"fmt"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

// evalArity lists every Eval op the checker accepts. Ops missing here are
// rejected as unsupported.
var evalArity = map[ir.Op]int{
	ir.OpLen: 1, ir.OpCap: 1, ir.OpPanicked: 0, ir.OpSlice: 3, ir.OpStrIndex: 2, ir.OpAdd: 2, ir.OpSub: 2, ir.OpMul: 2, ir.OpQuo: 2, ir.OpRem: 2, ir.OpNeg: 1,
	ir.OpEq: 2, ir.OpNe: 2, ir.OpLt: 2, ir.OpLe: 2, ir.OpGt: 2, ir.OpGe: 2,
	ir.OpConvert: 1, ir.OpShl: 2, ir.OpShr: 2, ir.OpAnd: 2, ir.OpOr: 2, ir.OpXor: 2, ir.OpAndNot: 2, ir.OpCom: 1, ir.OpNot: 1,
}

func (fc *funcChecker) checkEvalOp(s ir.Eval, args []ir.TypeID, dst ir.TypeID) error {
	op := s.Op
	want, ok := evalArity[op]
	if !ok {
		return fmt.Errorf("unsupported eval op %q", op)
	}
	if len(args) != want {
		return fmt.Errorf("op %s requires %d operand(s), got %d", op, want, len(args))
	}

	switch op {
	case ir.OpLen, ir.OpCap:
		valid := false
		switch fc.underlying(args[0]).(type) {
		case ir.SliceType:
			valid = true
		case ir.StringType, ir.ExternalType:
			valid = op == ir.OpLen
		}
		if !valid || fc.underlying(dst) != (ir.IntType{Bits: 64, Signed: true}) {
			return fmt.Errorf("invalid %s operand or result type", op)
		}
	case ir.OpPanicked:
		if !fc.harness || !fc.isBool(dst) {
			return fmt.Errorf("panicked requires a harness and bool result")
		}
	case ir.OpSlice:
		return fc.checkSliceOp(args, dst)
	case ir.OpStrIndex:
		if _, ok := fc.underlying(args[0]).(ir.StringType); !ok || !fc.isInt(args[1]) || fc.underlying(dst) != (ir.IntType{Bits: 8, Signed: false}) {
			return fmt.Errorf("invalid str_index operand or result type")
		}
	case ir.OpConvert:
		return fc.checkConvertOp(args[0], dst)
	case ir.OpShr, ir.OpShl:
		if !fc.isInt(args[0]) || !fc.isInt(args[1]) || !sameType(fc.prog, args[0], dst) {
			return fmt.Errorf("invalid shift types")
		}
	case ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpAndNot, ir.OpAdd, ir.OpSub, ir.OpMul, ir.OpQuo, ir.OpRem:
		_, str := fc.underlying(args[0]).(ir.StringType)
		valid := fc.isInt(args[0]) || op == ir.OpAdd && str
		if !valid || !sameType(fc.prog, args[0], args[1]) || !sameType(fc.prog, args[0], dst) {
			want := "integer"
			if op == ir.OpAdd {
				want = "integer or string"
			}
			return fmt.Errorf("op %s requires matching %s operand and result types", op, want)
		}
	case ir.OpNeg, ir.OpCom:
		if !fc.isInt(args[0]) || !sameType(fc.prog, args[0], dst) {
			return fmt.Errorf("op %s requires matching integer operand and result type", op)
		}
	case ir.OpEq, ir.OpNe:
		if _, ok := fc.underlying(args[0]).(ir.StructType); ok {
			return fmt.Errorf("op %s requires field-wise struct comparison", op)
		}
		if !sameType(fc.prog, args[0], args[1]) || !fc.isBool(dst) {
			return fmt.Errorf("op %s requires matching operand types and bool result", op)
		}
		if ptr, ok := fc.underlying(args[0]).(ir.PointerType); ok && ptr.ZeroSize {
			_, leftNil := s.Args[0].(ir.Const)
			_, rightNil := s.Args[1].(ir.Const)
			if !leftNil && !rightNil {
				return fmt.Errorf("unsupported comparison of pointers to zero-size type")
			}
		}
	case ir.OpLt, ir.OpLe, ir.OpGt, ir.OpGe:
		if !fc.isInt(args[0]) || !sameType(fc.prog, args[0], args[1]) || !fc.isBool(dst) {
			return fmt.Errorf("op %s requires matching integer operands and bool result", op)
		}
	case ir.OpNot:
		if !fc.isBool(args[0]) || !fc.isBool(dst) {
			return fmt.Errorf("op %s requires bool operand and result", op)
		}
	}
	return nil
}

func (fc *funcChecker) checkSliceOp(args []ir.TypeID, dst ir.TypeID) error {
	if !fc.isInt(args[1]) || !fc.isInt(args[2]) {
		return fmt.Errorf("invalid slice types")
	}
	if _, ok := fc.underlying(dst).(ir.StringType); ok {
		if _, ok := fc.underlying(args[0]).(ir.StringType); !ok {
			return fmt.Errorf("string slice requires string operand")
		}
		return nil
	}
	sl, ok := fc.underlying(dst).(ir.SliceType)
	if !ok {
		return fmt.Errorf("invalid slice types")
	}
	var elem ir.TypeID
	switch base := fc.underlying(args[0]).(type) {
	case ir.PointerType:
		array, ok := fc.underlying(base.Elem).(ir.ArrayType)
		if !ok {
			return fmt.Errorf("slice requires array pointer or slice")
		}
		elem = array.Elem
	case ir.SliceType:
		elem = base.Elem
	default:
		return fmt.Errorf("slice requires array pointer or slice")
	}
	if !sameType(fc.prog, elem, sl.Elem) {
		return fmt.Errorf("invalid slice element type")
	}
	return nil
}

func (fc *funcChecker) checkConvertOp(src, dst ir.TypeID) error {
	if iface, ok := fc.underlying(dst).(ir.InterfaceType); ok {
		if iface.Open {
			return nil
		}
		if source, ok := fc.underlying(src).(ir.InterfaceType); ok {
			if source.Open || len(source.Implementors) == 0 || slices.ContainsFunc(source.Implementors, func(t ir.TypeID) bool { return !slices.Contains(iface.Implementors, t) }) {
				return fmt.Errorf("convert: implementors of interface %d are not a subset of interface %d", src, dst)
			}
			return nil
		}
		if !slices.Contains(iface.Implementors, src) {
			return fmt.Errorf("convert: type %d is not an implementor of interface %d", src, dst)
		}
		return nil
	}
	if _, ok := fc.underlying(dst).(ir.StringType); ok {
		if _, ok := fc.underlying(src).(ir.StringType); ok {
			return nil
		}
	}
	if fc.isBool(src) && fc.isBool(dst) {
		return nil
	}
	if !fc.isInt(src) || !fc.isInt(dst) {
		return fmt.Errorf("convert requires integers")
	}
	return nil
}

func (fc *funcChecker) isInt(t ir.TypeID) bool  { _, ok := fc.underlying(t).(ir.IntType); return ok }
func (fc *funcChecker) isBool(t ir.TypeID) bool { _, ok := fc.underlying(t).(ir.BoolType); return ok }

func (fc *funcChecker) checkChoice(dst ir.TypeID, named bool) error {
	if named && !fc.harness {
		return fmt.Errorf("named input outside harness")
	}
	base := fc.underlying(dst)
	switch base.(type) {
	case ir.BoolType:
		return nil
	case ir.PointerType:
		if !named {
			return fmt.Errorf("pointer choice requires a named harness input")
		}
		return nil
	}
	if !fc.harness {
		return fmt.Errorf("only evaluation order choices allowed outside harness")
	}
	switch base.(type) {
	case ir.IntType, ir.StringType, ir.ArrayType, ir.StructType, ir.SliceType:
		return nil
	case ir.InterfaceType, ir.ExternalType:
		if !named {
			return nil
		}
	}
	if named {
		return fmt.Errorf("unsupported named harness input")
	}
	return fmt.Errorf("unsupported choose destination TypeID %d", dst)
}

func inRange[I ~int](id I, n int) bool {
	return id >= 0 && int(id) < n
}

func validTypeID(p *ir.Program, id ir.TypeID) bool { return inRange(id, len(p.Types)) }
func validFuncID(p *ir.Program, id ir.FuncID) bool { return inRange(id, len(p.Funcs)) }

func isType[T ir.Type](p *ir.Program, id ir.TypeID) bool {
	if !validTypeID(p, id) {
		return false
	}
	_, ok := p.Types[id].(T)
	return ok
}

func sameType(p *ir.Program, a, b ir.TypeID) bool {
	if !validTypeID(p, a) || !validTypeID(p, b) {
		return false
	}
	if a == b {
		return true
	}
	// Only scalar types compare structurally; aggregates hold slice fields.
	switch p.Types[a].(type) {
	case ir.IntType, ir.StringType, ir.BoolType:
		return p.Types[a] == p.Types[b]
	}
	return false
}

func (fc *funcChecker) checkIntrinsic(s ir.Call) error {
	sig, ok := ir.BitsSignature(s.Callee.Name)
	if !ok || len(s.Args) != sig.Args || len(s.Dsts) != sig.Results {
		return fmt.Errorf("invalid intrinsic signature for %q", s.Callee.Name)
	}
	word := ir.IntType{Bits: sig.Width}
	result := word
	if sig.SignedResult {
		result = ir.IntType{Bits: 64, Signed: true}
	}
	return fc.checkCallOperands(s, func(_ int, ty ir.TypeID) error {
		if fc.prog.Types[ty] != word {
			return fmt.Errorf("%s argument type mismatch", s.Callee.Name)
		}
		return nil
	}, func(_ int, ty ir.TypeID) error {
		if fc.prog.Types[ty] != result {
			return fmt.Errorf("%s result type mismatch", s.Callee.Name)
		}
		return nil
	})
}

func (fc *funcChecker) checkCallOperands(s ir.Call, argType func(int, ir.TypeID) error, resultType func(int, ir.TypeID) error) error {
	for i, arg := range s.Args {
		ty, err := fc.operandType(arg)
		if err != nil {
			return err
		}
		if argType != nil {
			if err := argType(i, ty); err != nil {
				return err
			}
		}
	}
	for i, dst := range s.Dsts {
		ty, err := fc.defineValue(dst)
		if err != nil {
			return err
		}
		if resultType != nil {
			if err := resultType(i, ty); err != nil {
				return err
			}
		}
	}
	return nil
}
