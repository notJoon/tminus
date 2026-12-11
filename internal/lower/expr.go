package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

var binaryOps = map[token.Token]ir.Op{
	token.ADD: ir.OpAdd, token.SUB: ir.OpSub, token.MUL: ir.OpMul, token.QUO: ir.OpQuo,
	token.AND: ir.OpAnd, token.OR: ir.OpOr, token.XOR: ir.OpXor, token.AND_NOT: ir.OpAndNot,
	token.SHL: ir.OpShl, token.SHR: ir.OpShr,
	token.EQL: ir.OpEq, token.NEQ: ir.OpNe,
	token.LSS: ir.OpLt, token.LEQ: ir.OpLe, token.GTR: ir.OpGt, token.GEQ: ir.OpGe,
}

var unaryOps = map[token.Token]ir.Op{
	token.SUB: ir.OpNeg,
	token.XOR: ir.OpCom,
	token.NOT: ir.OpNot,
}

func (fb *funcBuilder) evalExpr(expr ast.Expr) (ir.Operand, error) {
	expr = ast.Unparen(expr)
	tv, ok := fb.l.pkg.Info.Types[expr]
	if !ok {
		return nil, fmt.Errorf("%s: missing type info for %T", fb.l.pos(expr), expr)
	}
	tyID, err := fb.l.lowerType(tv.Type)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(expr), err)
	}
	if tv.Value != nil {
		return fb.constOperand(tyID, tv.Value)
	}

	switch e := expr.(type) {
	case *ast.Ident, *ast.StarExpr, *ast.SelectorExpr, *ast.IndexExpr:
		p, err := fb.place(e)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(e, p)
		return fb.load(e, tyID, p), nil

	case *ast.CallExpr:
		v, err := fb.call(e)
		if err != nil {
			return nil, err
		}
		if len(v) != 1 {
			return nil, fmt.Errorf("%s: expected single result", fb.l.pos(e))
		}
		return v[0], nil

	case *ast.BinaryExpr:
		if e.Op == token.LAND || e.Op == token.LOR {
			lhs, err := fb.evalExpr(e.X)
			if err != nil {
				return nil, err
			}
			return fb.shortCircuit(e, lhs, e.Op == token.LOR, func() (ir.Operand, error) { return fb.evalExpr(e.Y) })
		}
		op, ok := binaryOps[e.Op]
		if !ok {
			return nil, fmt.Errorf("%s: unsupported binary operator %s", fb.l.pos(e), e.Op)
		}
		if count, ok := fb.untypedShiftCount(op, e.Y); ok {
			lhs, err := fb.evalExpr(e.X)
			if err != nil {
				return nil, err
			}
			return fb.binary(e, op, tyID, lhs, count), nil
		}
		args, err := fb.orderedOperands([]ast.Expr{e.X, e.Y})
		if err != nil {
			return nil, err
		}
		return fb.binary(e, op, tyID, args[0], args[1]), nil

	case *ast.UnaryExpr:
		if e.Op == token.AND {
			return fb.address(e.X, tyID)
		}
		if e.Op == token.ADD {
			return fb.evalExpr(e.X)
		}
		op, ok := unaryOps[e.Op]
		if !ok {
			return nil, fmt.Errorf("%s: unsupported unary operator %s", fb.l.pos(e), e.Op)
		}
		arg, err := fb.evalExpr(e.X)
		if err != nil {
			return nil, err
		}
		return fb.emitEval(e, op, tyID, arg), nil

	default:
		return nil, fmt.Errorf("%s: unsupported Go expression %T", fb.l.pos(expr), expr)
	}
}

func (fb *funcBuilder) exprList(es []ast.Expr) ([]ir.Operand, error) {
	if len(es) == 1 {
		if c, ok := ast.Unparen(es[0]).(*ast.CallExpr); ok && fb.l.pkg.Info.Types[es[0]].Value == nil {
			return fb.call(c)
		}
	}
	return fb.orderedOperands(es)
}

// Go converts an untyped constant shift count to uint.
func (fb *funcBuilder) untypedShiftCount(op ir.Op, e ast.Expr) (ir.Operand, bool) {
	if (op != ir.OpShl && op != ir.OpShr) || e == nil {
		return nil, false
	}
	tv := fb.l.pkg.Info.Types[e]
	b, ok := tv.Type.(*types.Basic)
	if !ok || b.Info()&types.IsUntyped == 0 || tv.Value == nil {
		return nil, false
	}
	count, ok := constant.Uint64Val(constant.ToInt(tv.Value))
	if !ok {
		return nil, false
	}
	return ir.Const{Type: fb.l.intern(ir.IntType{Bits: 64}), Int: new(big.Int).SetUint64(count)}, true
}

func (fb *funcBuilder) binary(e ast.Node, op ir.Op, tyID ir.TypeID, lhs, rhs ir.Operand) ir.Operand {
	if op == ir.OpShl || op == ir.OpShr {
		ty := fb.operandType(rhs)
		_, constant := rhs.(ir.Const)
		if !constant && fb.l.baseType(ty).(ir.IntType).Signed {
			fb.trap(e, ir.TrapNegativeShift, ir.OpLt, rhs, ir.Const{Type: ty, Int: big.NewInt(0)})
		}
	}
	if op == ir.OpQuo {
		fb.trap(e, ir.TrapDivZero, ir.OpEq, rhs, ir.Const{Type: tyID, Int: big.NewInt(0)})
	}
	return fb.emitEval(e, op, tyID, lhs, rhs)
}

func (fb *funcBuilder) constOperand(tyID ir.TypeID, val constant.Value) (ir.Operand, error) {
	switch fb.l.baseType(tyID).(type) {
	case ir.IntType:
		iv := constant.ToInt(val)
		if iv.Kind() != constant.Int {
			return nil, fmt.Errorf("non-integer constant %s", val)
		}
		switch raw := constant.Val(iv).(type) {
		case int64:
			return ir.Const{Type: tyID, Int: big.NewInt(raw)}, nil
		case *big.Int:
			return ir.Const{Type: tyID, Int: new(big.Int).Set(raw)}, nil
		default:
			return nil, fmt.Errorf("unexpected constant representation %T", raw)
		}
	case ir.BoolType:
		if val.Kind() != constant.Bool {
			return nil, fmt.Errorf("non-bool constant %s", val)
		}
		return ir.Const{Type: tyID, Bool: constant.BoolVal(val)}, nil
	default:
		return nil, fmt.Errorf("unsupported constant type ID %d", tyID)
	}
}

// aggregateBase resolves the struct or array receiver of a field or index place:
// either a pointer expression (dereferenced) or an addressable local variable.
func (fb *funcBuilder) aggregateBase(at ast.Node, x ast.Expr) (ir.Place, error) {
	if _, ok := fb.l.pkg.Info.TypeOf(x).Underlying().(*types.Pointer); ok {
		ptr, err := fb.evalExpr(x)
		return ir.Deref{Ptr: ptr}, err
	}
	if id, ok := ast.Unparen(x).(*ast.Ident); ok {
		loc, err := fb.lookupLocal(id)
		return ir.Local{Local: loc}, err
	}
	return nil, fmt.Errorf("%s: unsupported aggregate base", fb.l.pos(at))
}

func (fb *funcBuilder) indexPlace(e *ast.IndexExpr) (ir.Index, error) {
	t := fb.l.pkg.Info.TypeOf(e.X).Underlying()
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem().Underlying()
	}
	if _, ok := t.(*types.Array); !ok {
		return ir.Index{}, fmt.Errorf("%s: unsupported index base", fb.l.pos(e))
	}
	base, err := fb.aggregateBase(e, e.X)
	if err != nil {
		return ir.Index{}, err
	}
	if fb.l.pkg.Info.Types[e.Index].Value == nil {
		return ir.Index{}, fmt.Errorf("%s: nonconstant index is unsupported", fb.l.pos(e.Index))
	}
	idx, err := fb.evalExpr(e.Index)
	return ir.Index{Base: base, Index: idx}, err
}

func (fb *funcBuilder) fieldPlace(e *ast.SelectorExpr) (ir.Place, error) {
	sel := fb.l.pkg.Info.Selections[e]
	if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
		return nil, fmt.Errorf("%s: unsupported field selection", fb.l.pos(e))
	}
	base, err := fb.aggregateBase(e, e.X)
	if err != nil {
		return nil, err
	}
	return ir.FieldOf{Base: base, Field: sel.Index()[0]}, nil
}

func (fb *funcBuilder) place(e ast.Expr) (ir.Place, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		loc, err := fb.lookupLocal(x)
		return ir.Local{Local: loc}, err
	case *ast.StarExpr:
		v, err := fb.evalExpr(x.X)
		return ir.Deref{Ptr: v}, err
	case *ast.SelectorExpr:
		return fb.fieldPlace(x)
	case *ast.IndexExpr:
		return fb.indexPlace(x)
	default:
		return nil, fmt.Errorf("%s: unsupported assignment target %T", fb.l.pos(e), e)
	}
}

func (fb *funcBuilder) placeTraps(n ast.Node, p ir.Place) {
	if f, ok := p.(ir.FieldOf); ok {
		p = f.Base
	}
	switch dst := p.(type) {
	case ir.Deref:
		fb.nilTrap(n, dst.Ptr)
	case ir.Index:
		boolTy := fb.l.intern(ir.BoolType{})
		if d, ok := dst.Base.(ir.Deref); ok {
			fb.nilTrap(n, d.Ptr)
		}
		// go/types checked this constant against the array length.
		fb.emit(ir.Trap{Origin: fb.at(n), Kind: ir.TrapBounds, Cond: ir.Const{Type: boolTy}})
	}
}

func (fb *funcBuilder) address(e ast.Expr, ty ir.TypeID) (ir.Operand, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		loc, err := fb.lookupLocal(x)
		if err != nil {
			return nil, err
		}
		dst := fb.allocValue(ty)
		fb.emit(ir.AddrOf{Origin: fb.at(e), Dst: dst, Src: ir.Local{Local: loc}})
		return ir.Value{ID: dst}, nil
	case *ast.StarExpr:
		p, err := fb.place(x)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(x, p)
		return p.(ir.Deref).Ptr, nil
	}
	return nil, fmt.Errorf("%s: unsupported addressable expression %T", fb.l.pos(e), e)
}

// calleeFunc resolves the target function of a call Fun expression and, for
// selector forms (pkg.F or x.M), returns the selector expression.
func calleeFunc(info *types.Info, fun ast.Expr) (*types.Func, *ast.SelectorExpr) {
	switch x := ast.Unparen(fun).(type) {
	case *ast.Ident:
		f, _ := info.Uses[x].(*types.Func)
		return f, nil
	case *ast.SelectorExpr:
		f, _ := info.Uses[x.Sel].(*types.Func)
		return f, x
	default:
		return nil, nil
	}
}

func (fb *funcBuilder) call(c *ast.CallExpr) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	if info.Types[c.Fun].IsType() {
		ty, err := fb.l.lowerType(info.TypeOf(c))
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		v, err := fb.evalExpr(c.Args[0])
		if err != nil {
			return nil, err
		}
		if _, ok := fb.l.baseType(ty).(ir.IntType); !ok {
			return nil, fmt.Errorf("%s: unsupported conversion", fb.l.pos(c))
		}
		return []ir.Operand{fb.emitEval(c, ir.OpConvert, ty, v)}, nil
	}

	f, sel := calleeFunc(info, c.Fun)
	if f == nil {
		return nil, fmt.Errorf("%s: unsupported call target", fb.l.pos(c))
	}
	var recvSel *ast.SelectorExpr
	if sel != nil && info.Selections[sel] != nil {
		ms := info.Selections[sel]
		if ms.Kind() != types.MethodVal || len(ms.Index()) != 1 {
			return nil, fmt.Errorf("%s: unsupported method selection", fb.l.pos(sel))
		}
		recvSel = sel
	}

	var callee ir.Callee
	if id, ok := fb.l.funcIDs[f.Origin()]; ok {
		callee = ir.Callee{Kind: ir.CalleeFunc, Func: id}
		caller := ir.FuncID(len(fb.l.prog.Funcs))
		fb.l.edges[caller] = append(fb.l.edges[caller], callEdge{id, c})
	} else if f.Pkg() != nil && f.Pkg().Path() == "math/bits" {
		callee = ir.Callee{Kind: ir.CalleeIntrinsic, Name: "bits." + f.Name()}
		if _, ok := ir.BitsSignature(callee.Name); !ok {
			return nil, fmt.Errorf("%s: unsupported intrinsic %s", fb.l.pos(c), callee.Name)
		}
	} else {
		return nil, fmt.Errorf("%s: unsupported call to %s", fb.l.pos(c), f.FullName())
	}

	sig := f.Type().(*types.Signature)
	args := []ir.Operand{}
	if recvSel != nil {
		v, err := fb.evalReceiver(c, recvSel, sig.Recv().Type())
		if err != nil {
			return nil, err
		}
		args = append(args, v)
	}
	vs, err := fb.exprList(c.Args)
	if err != nil {
		return nil, err
	}
	args = append(args, vs...)

	dsts := make([]ir.ValueID, sig.Results().Len())
	results := make([]ir.Operand, len(dsts))
	for i := range dsts {
		ty, err := fb.l.lowerType(sig.Results().At(i).Type())
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		dsts[i] = fb.allocValue(ty)
		results[i] = ir.Value{ID: dsts[i]}
	}
	fb.emit(ir.Call{Origin: fb.at(c), Callee: callee, Args: args, Dsts: dsts})
	return results, nil
}

func (fb *funcBuilder) evalReceiver(c *ast.CallExpr, recvSel *ast.SelectorExpr, want types.Type) (ir.Operand, error) {
	ty, err := fb.l.lowerType(want)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
	}
	recv := recvSel.X
	addr, deref := recvMode(fb.l.pkg.Info, recvSel)
	// A receiver read may overlap a call in an argument.
	if !addr && (deref || fb.effects(recv).read) && slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return fb.effects(a).calls > 0 }) {
		return nil, fmt.Errorf("%s: unsupported receiver evaluation order", fb.l.pos(recv))
	}
	if addr {
		return fb.address(recv, ty)
	}
	v, err := fb.evalExpr(recv)
	if err != nil || !deref {
		return v, err
	}
	fb.nilTrap(recv, v)
	return fb.load(recv, ty, ir.Deref{Ptr: v}), nil
}
