package lower

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

type callEdge struct {
	to ir.FuncID
	at *ast.CallExpr
}

func (l *lowerer) checkRecursion() error {
	state := make([]uint8, len(l.prog.Funcs))
	var visit func(ir.FuncID) error
	visit = func(id ir.FuncID) error {
		state[id] = 1
		for _, e := range l.edges[id] {
			switch state[e.to] {
			case 1:
				return fmt.Errorf("%s: recursive call to %s", l.pos(e.at), l.prog.Funcs[e.to].Name)
			case 0:
				if err := visit(e.to); err != nil {
					return err
				}
			}
		}
		state[id] = 2
		return nil
	}
	for i := range state {
		if state[i] == 0 {
			if err := visit(ir.FuncID(i)); err != nil {
				return err
			}
		}
	}
	return nil
}

func (fb *funcBuilder) exprList(es []ast.Expr) ([]ir.Operand, error) {
	if len(es) == 1 {
		if c, ok := ast.Unparen(es[0]).(*ast.CallExpr); ok && fb.l.pkg.Info.Types[es[0]].Value == nil {
			return fb.call(c)
		}
	}
	return fb.orderedOperands(es)
}

func (fb *funcBuilder) operandType(v ir.Operand) ir.TypeID {
	if c, ok := v.(ir.Const); ok {
		return c.Type
	}
	return fb.fn.Values[v.(ir.Value).ID]
}

func (fb *funcBuilder) load(n ast.Node, ty ir.TypeID, p ir.Place) ir.Operand {
	dst := fb.allocValue(ty)
	fb.fn.Body = append(fb.fn.Body, ir.Load{Origin: fb.origin(fb.l.spanOf(n)), Dst: dst, Src: p})
	return ir.Value{ID: dst}
}

func (fb *funcBuilder) trap(n ast.Node, k ir.TrapKind, op ir.Op, a, b ir.Operand) {
	c := fb.emitEval(n, op, fb.l.intern(ir.BoolType{}), a, b)
	fb.fn.Body = append(fb.fn.Body, ir.Trap{Origin: fb.origin(fb.l.spanOf(n)), Kind: k, Cond: c})
}

// nilTrap panics with nil_deref when the pointer p is nil.
func (fb *funcBuilder) nilTrap(n ast.Node, p ir.Operand) {
	fb.trap(n, ir.TrapNilDeref, ir.OpEq, p, ir.Const{Type: fb.operandType(p)})
}

func (fb *funcBuilder) deref(n ast.Node, ty ir.TypeID, v ir.Operand) ir.Operand {
	fb.nilTrap(n, v)
	return fb.load(n, ty, ir.Deref{Ptr: v})
}

func (fb *funcBuilder) address(e ast.Expr, ty ir.TypeID) (ir.Operand, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		loc, err := fb.lookupLocal(x)
		if err != nil {
			return nil, err
		}
		dst := fb.allocValue(ty)
		fb.fn.Body = append(fb.fn.Body, ir.AddrOf{Origin: fb.origin(fb.l.spanOf(e)), Dst: dst, Src: ir.Local{Local: loc}})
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
	var f *types.Func
	var recv ast.Expr
	var recvSel *ast.SelectorExpr
	switch x := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		f, _ = info.Uses[x].(*types.Func)
	case *ast.SelectorExpr:
		f, _ = info.Uses[x.Sel].(*types.Func)
		if sel := info.Selections[x]; sel != nil {
			if sel.Kind() != types.MethodVal || len(sel.Index()) != 1 {
				return nil, fmt.Errorf("%s: unsupported method selection", fb.l.pos(x))
			}
			recv, recvSel = x.X, x
		}
	}
	if f == nil {
		return nil, fmt.Errorf("%s: unsupported call target", fb.l.pos(c))
	}
	callee := ir.Callee{Kind: ir.CalleeFunc}
	sig := f.Type().(*types.Signature)
	args := []ir.Operand{}
	if id, ok := fb.l.funcIDs[f.Origin()]; ok {
		callee.Func = id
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
	if recv != nil {
		want := sig.Recv().Type()
		ty, err := fb.l.lowerType(want)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		addr, deref := recvMode(info, recvSel)
		// A receiver read may overlap a call in an argument.
		if !addr && (deref || fb.effects(recv).read) && slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return fb.effects(a).calls > 0 }) {
			return nil, fmt.Errorf("%s: unsupported receiver evaluation order", fb.l.pos(recv))
		}
		var v ir.Operand
		if addr {
			v, err = fb.address(recv, ty)
		} else {
			v, err = fb.evalExpr(recv)
			if err == nil && deref {
				v = fb.deref(recv, ty, v)
			}
		}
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
	fb.fn.Body = append(fb.fn.Body, ir.Call{Origin: fb.origin(fb.l.spanOf(c)), Callee: callee, Args: args, Dsts: dsts})
	return results, nil
}

func (fb *funcBuilder) fieldPlace(e *ast.SelectorExpr) (ir.Place, error) {
	info := fb.l.pkg.Info
	sel := info.Selections[e]
	if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
		return nil, fmt.Errorf("%s: unsupported field selection", fb.l.pos(e))
	}
	var base ir.Place
	if _, ok := info.TypeOf(e.X).Underlying().(*types.Pointer); ok {
		ptr, err := fb.evalExpr(e.X)
		if err != nil {
			return nil, err
		}
		base = ir.Deref{Ptr: ptr}
	} else if id, ok := ast.Unparen(e.X).(*ast.Ident); ok {
		loc, err := fb.lookupLocal(id)
		if err != nil {
			return nil, err
		}
		base = ir.Local{Local: loc}
	} else {
		return nil, fmt.Errorf("%s: unsupported field base", fb.l.pos(e))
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

func (fb *funcBuilder) placeTraps(e ast.Expr, p ir.Place) {
	if f, ok := p.(ir.FieldOf); ok {
		p = f.Base
	}
	switch dst := p.(type) {
	case ir.Deref:
		fb.nilTrap(e, dst.Ptr)
	case ir.Index:
		fb.indexTraps(ast.Unparen(e).(*ast.IndexExpr), dst)
	}
}
