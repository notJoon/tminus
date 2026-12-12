package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"github.com/notJoon/tminus/internal/ir"
)

// recvMode reports whether a method call on sel takes the address of its
// receiver (pointer method on a value) or dereferences it (value method on a
// pointer).
func recvMode(info *types.Info, sel *ast.SelectorExpr) (addr, deref bool) {
	s := info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal {
		return false, false
	}
	_, want := s.Obj().Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer)
	base := s.Recv()
	for _, i := range s.Index()[:len(s.Index())-1] {
		if ptr, ok := base.Underlying().(*types.Pointer); ok {
			base = ptr.Elem()
		}
		base = base.Underlying().(*types.Struct).Field(i).Type()
	}
	_, got := base.Underlying().(*types.Pointer)
	return want && !got, got && !want
}

// A call can change a local through a previously captured address.
func (fb *funcBuilder) markAddresses(body *ast.BlockStmt) {
	fb.effectCache = make(map[ast.Expr]exprEffects)
	fb.addressed = make(map[types.Object]bool)
	info := fb.l.pkg.Info
	ast.Inspect(body, func(n ast.Node) bool {
		var e ast.Expr
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				e = x.X
			}
		case *ast.SelectorExpr:
			if addr, _ := recvMode(info, x); addr {
				e = x.X
			}
		case *ast.SliceExpr:
			if _, arr := info.TypeOf(x.X).Underlying().(*types.Array); arr {
				e = x.X
			}
		}
		if e != nil {
			for {
				sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
				if !ok {
					break
				}
				e = sel.X
			}
			if id, ok := ast.Unparen(e).(*ast.Ident); ok {
				fb.addressed[info.Uses[id]] = true
			}
		}
		return true
	})
}

type exprEffects struct {
	calls int
	read  bool
}

// Combine each child expression once per function.
func (fb *funcBuilder) effects(e ast.Expr) exprEffects {
	if fx, ok := fb.effectCache[e]; ok {
		return fx
	}
	var fx exprEffects
	info := fb.l.pkg.Info
	ast.Inspect(e, func(n ast.Node) bool {
		if child, ok := n.(ast.Expr); ok && child != e {
			sub := fb.effects(child)
			fx.calls += sub.calls
			fx.read = fx.read || sub.read
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if f, _ := calleeFunc(info, x.Fun); f != nil && f.Pkg() == fb.l.pkg.Pkg || builtinName(info, x.Fun) == "copy" {
				fx.calls++
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if _, ok := ast.Unparen(x.X).(*ast.Ident); ok {
					return false
				}
			}
		case *ast.Ident:
			fx.read = fx.read || fb.addressed[info.Uses[x]]
		case *ast.StarExpr:
			fx.read = true
		case *ast.IndexExpr:
			switch info.TypeOf(x.X).Underlying().(type) {
			case *types.Pointer, *types.Slice:
				fx.read = true
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil {
				if sel.Kind() == types.MethodVal {
					addr, deref := recvMode(info, x)
					if _, local := ast.Unparen(x.X).(*ast.Ident); local && addr && !sel.Indirect() {
						return false
					}
					fx.read = fx.read || deref || len(sel.Index()) > 1 && sel.Indirect()
				} else {
					fx.read = fx.read || sel.Indirect()
				}
			}
		}
		return true
	})
	fb.effectCache[e] = fx
	return fx
}

// Each independent scalar read can observe any boundary between sibling calls.
func (fb *funcBuilder) orderedOperands(es []ast.Expr) ([]ir.Operand, error) {
	vals := make([]ir.Operand, len(es))
	var calls []int
	var reads []bool
	total := 0
	if len(es) > 1 {
		calls = make([]int, len(es))
		reads = make([]bool, len(es))
		for i, e := range es {
			fx := fb.effects(e)
			calls[i], reads[i] = fx.calls, fx.read
			total += calls[i]
		}
	}
	if total == 0 {
		for i, e := range es {
			v, err := fb.evalExpr(e)
			if err != nil {
				return nil, err
			}
			vals[i] = v
		}
		return vals, nil
	}

	slots := make(map[int]ir.Local)
	for i, e := range es {
		if !reads[i] || total == calls[i] {
			continue
		}
		safe := false
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			safe = true
		case *ast.IndexExpr:
			_, local := ast.Unparen(x.X).(*ast.Ident)
			_, arr := fb.l.pkg.Info.TypeOf(x.X).Underlying().(*types.Array)
			safe = local && arr && fb.l.pkg.Info.Types[x.Index].Value != nil
		}
		if !safe {
			return nil, fmt.Errorf("%s: unsupported evaluation order across calls", fb.l.pos(e))
		}
		for _, n := range calls {
			if n > 1 {
				return nil, fmt.Errorf("%s: unsupported evaluation order across nested calls", fb.l.pos(e))
			}
		}
		v, err := fb.evalExpr(e)
		if err != nil {
			return nil, err
		}
		slot := ir.Local{Local: fb.addSpecLocal("", fb.operandType(v))}
		slots[i] = slot
		fb.emit(ir.Assign{Origin: fb.at(e), Dst: slot, Src: v})
	}
	for i, e := range es {
		if _, ok := slots[i]; ok {
			continue
		}
		v, err := fb.evalExpr(e)
		if err != nil {
			return nil, err
		}
		vals[i] = v
		if calls[i] == 0 {
			continue
		}
		for j, read := range es {
			slot, ok := slots[j]
			if !ok {
				continue
			}
			v, err := fb.evalExpr(read)
			if err != nil {
				return nil, err
			}
			dst := fb.allocValue(fb.l.intern(ir.BoolType{}))
			fb.emit(ir.Choose{Origin: fb.at(read), Dst: dst})
			fb.emitIf(read, ir.Value{ID: dst}, ir.Block{ir.Assign{Origin: fb.at(read), Dst: slot, Src: v}}, nil)
		}
	}
	for i, e := range es {
		if slot, ok := slots[i]; ok {
			vals[i] = fb.load(e, fb.fn.Locals[slot.Local].Type, slot)
		}
	}
	return vals, nil
}

// Check reads used to locate destinations against calls in other operands.
func (fb *funcBuilder) assignmentOrder(s *ast.AssignStmt) error {
	var operands []ast.Expr
	for _, lhs := range s.Lhs {
		switch x := ast.Unparen(lhs).(type) {
		case *ast.StarExpr:
			operands = append(operands, x.X)
		case *ast.SelectorExpr:
			if fb.l.pkg.Info.Selections[x] == nil {
				continue
			}
			if _, ptr := fb.l.pkg.Info.TypeOf(x.X).Underlying().(*types.Pointer); ptr {
				operands = append(operands, x.X)
			}
		case *ast.IndexExpr:
			if _, ptr := fb.l.pkg.Info.TypeOf(x.X).Underlying().(*types.Pointer); ptr {
				operands = append(operands, x.X)
			}
			operands = append(operands, x.Index)
		}
	}
	if len(operands) == 0 {
		return nil
	}
	left := len(operands)
	operands = append(operands, s.Rhs...)
	for i, read := range operands {
		if !fb.effects(read).read {
			continue
		}
		var local types.Object
		if id, ok := ast.Unparen(read).(*ast.Ident); ok {
			local = fb.l.pkg.Info.Uses[id]
		}
		for j, other := range operands {
			if i != j && (i < left || j < left) && fb.callMayWrite(other, local) {
				return fmt.Errorf("%s: unsupported assignment evaluation order", fb.l.pos(read))
			}
		}
	}
	return nil
}

// Check whether a call argument or receiver can reach the storage being read.
func (fb *funcBuilder) callMayWrite(e ast.Expr, local types.Object) bool {
	if fb.effects(e).calls == 0 {
		return false
	}
	info := fb.l.pkg.Info
	var localArray *types.Array
	if local != nil {
		localArray, _ = local.Type().Underlying().(*types.Array)
	}
	reaches := func(arg ast.Expr, ty types.Type, implicitAddr bool) bool {
		addr, explicit := ast.Unparen(arg).(*ast.UnaryExpr)
		if explicit && addr.Op == token.AND {
			arg = addr.X
			implicitAddr = true
		}
		for {
			if sl, ok := types.Unalias(ty).(*types.Slice); ok {
				return local == nil || localArray != nil && types.Identical(localArray.Elem(), sl.Elem())
			}
			ptr, ok := types.Unalias(ty).(*types.Pointer)
			if !ok {
				return false
			}
			ty = ptr.Elem()
			if local == nil {
				return true
			}
			if types.Identical(ty, local.Type()) {
				id, named := ast.Unparen(arg).(*ast.Ident)
				if !implicitAddr || !named || info.Uses[id] == local {
					return true
				}
			}
			implicitAddr = false
		}
	}
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if found || !ok {
			return !found
		}
		if info.Types[c.Fun].IsType() {
			return true
		}
		if builtinName(info, c.Fun) == "copy" && len(c.Args) > 0 {
			found = found || reaches(c.Args[0], info.TypeOf(c.Args[0]), false)
			return !found
		}
		if _, sel := calleeFunc(info, c.Fun); sel != nil {
			if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				addr, _ := recvMode(info, sel)
				found = reaches(sel.X, s.Obj().Type().(*types.Signature).Recv().Type(), addr)
			}
		}
		for _, arg := range c.Args {
			found = found || reaches(arg, info.TypeOf(arg), false)
		}
		return !found
	})
	return found
}

func builtinName(info *types.Info, fun ast.Expr) string {
	if id, ok := ast.Unparen(fun).(*ast.Ident); ok {
		if b, ok := info.Uses[id].(*types.Builtin); ok {
			return b.Name()
		}
	}
	return ""
}
