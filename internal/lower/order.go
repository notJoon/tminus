package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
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
	base := walkFields(s.Recv(), s.Index()[:len(s.Index())-1], nil)
	_, got := base.Underlying().(*types.Pointer)
	return want && !got, got && !want
}

type exprEffects struct {
	calls int
	read  bool
}

// effectAnalyzer owns intra-function evaluation-order interference checks:
// tracking local address captures, expression read/call effects, and potential
// memory writes across source functions, copy, and interface dispatchers.
type effectAnalyzer struct {
	pkg       *frontend.TypedPackage
	worlds    *worldCache
	addressed map[types.Object]bool
	cache     map[ast.Expr]exprEffects
}

func newEffectAnalyzer(pkg *frontend.TypedPackage, worlds *worldCache, body *ast.BlockStmt) *effectAnalyzer {
	ea := &effectAnalyzer{
		pkg:       pkg,
		worlds:    worlds,
		addressed: make(map[types.Object]bool),
		cache:     make(map[ast.Expr]exprEffects),
	}
	info := pkg.Info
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
				ea.addressed[info.Uses[id]] = true
			}
		}
		return true
	})
	return ea
}

func (ea *effectAnalyzer) pos(n ast.Node) token.Position {
	return ea.pkg.Fset.PositionFor(n.Pos(), false)
}

// effects combines each child expression once per function.
func (ea *effectAnalyzer) effects(e ast.Expr) exprEffects {
	if fx, ok := ea.cache[e]; ok {
		return fx
	}
	var fx exprEffects
	info := ea.pkg.Info
	ast.Inspect(e, func(n ast.Node) bool {
		if child, ok := n.(ast.Expr); ok && child != e {
			sub := ea.effects(child)
			fx.calls += sub.calls
			fx.read = fx.read || sub.read
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if ea.isStatefulCall(x) {
				fx.calls++
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if _, ok := ast.Unparen(x.X).(*ast.Ident); ok {
					return false
				}
			}
		case *ast.Ident:
			fx.read = fx.read || ea.addressed[info.Uses[x]]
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
	ea.cache[e] = fx
	return fx
}

func (ea *effectAnalyzer) repeatableRead(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return true
	case *ast.IndexExpr:
		_, local := ast.Unparen(x.X).(*ast.Ident)
		_, arr := ea.pkg.Info.TypeOf(x.X).Underlying().(*types.Array)
		return local && arr && ea.pkg.Info.Types[x.Index].Value != nil
	default:
		return false
	}
}

func (ea *effectAnalyzer) addressedIn(start, end token.Pos) types.Object {
	var hit types.Object
	for v := range ea.addressed {
		if v.Pos() >= start && v.Pos() < end && (hit == nil || v.Pos() < hit.Pos()) {
			hit = v
		}
	}
	return hit
}

func (ea *effectAnalyzer) checkUpdate(n ast.Node, lhs, rhs ast.Expr) error {
	if rhs != nil && ea.effects(rhs).calls > 0 && ea.effects(lhs).read {
		return fmt.Errorf("%s: unsupported compound assignment evaluation order", ea.pos(n))
	}
	return nil
}

func (ea *effectAnalyzer) checkReceiver(recvSel *ast.SelectorExpr, args []ast.Expr) error {
	recv := recvSel.X
	sel := ea.pkg.Info.Selections[recvSel]
	addr, deref := recvMode(ea.pkg.Info, recvSel)
	if (sel.Indirect() && len(sel.Index()) > 1 || !addr && (deref || ea.effects(recv).read)) &&
		slices.ContainsFunc(args, func(a ast.Expr) bool { return ea.effects(a).calls > 0 }) {
		return fmt.Errorf("%s: unsupported receiver evaluation order", ea.pos(recv))
	}
	return nil
}

// checkAssign checks reads used to locate destinations against calls in other operands.
func (ea *effectAnalyzer) checkAssign(targets, rhs []ast.Expr) error {
	info := ea.pkg.Info
	var operands []ast.Expr
	for _, lhs := range targets {
		switch x := ast.Unparen(lhs).(type) {
		case *ast.StarExpr:
			operands = append(operands, x.X)
		case *ast.SelectorExpr:
			if info.Selections[x] == nil {
				continue
			}
			if _, ptr := info.TypeOf(x.X).Underlying().(*types.Pointer); ptr {
				operands = append(operands, x.X)
			}
		case *ast.IndexExpr:
			if _, ptr := info.TypeOf(x.X).Underlying().(*types.Pointer); ptr {
				operands = append(operands, x.X)
			}
			operands = append(operands, x.Index)
		}
	}
	if len(operands) == 0 {
		return nil
	}
	left := len(operands)
	operands = append(operands, rhs...)
	for i, read := range operands {
		if !ea.effects(read).read {
			continue
		}
		var local types.Object
		if id, ok := ast.Unparen(read).(*ast.Ident); ok {
			local = info.Uses[id]
		}
		for j, other := range operands {
			if i != j && (i < left || j < left) && ea.callMayWrite(other, local) {
				return fmt.Errorf("%s: unsupported assignment evaluation order", ea.pos(read))
			}
		}
	}
	return nil
}

func (ea *effectAnalyzer) isStatefulCall(c *ast.CallExpr) bool {
	info := ea.pkg.Info
	if builtinName(info, c.Fun) == "copy" {
		return true
	}
	f, sel := calleeFunc(info, c.Fun)
	if sel != nil && info.Selections[sel] != nil && types.IsInterface(info.TypeOf(sel.X)) {
		return true
	}
	return f != nil && ea.pkg.Sources[f.Pkg()]
}

func (ea *effectAnalyzer) typeCanReach(ty types.Type, local types.Object, seen map[types.Type]bool) bool {
	if ty == nil {
		return false
	}
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	var localArray *types.Array
	if local != nil {
		localArray, _ = local.Type().Underlying().(*types.Array)
	}
	switch t := ty.Underlying().(type) {
	case *types.Slice:
		return local == nil || localArray != nil && types.Identical(localArray.Elem(), t.Elem())
	case *types.Pointer:
		return local == nil || types.Identical(t.Elem(), local.Type()) || ea.typeCanReach(t.Elem(), local, seen)
	case *types.Array:
		return t.Len() > 0 && ea.typeCanReach(t.Elem(), local, seen)
	case *types.Struct:
		for field := range t.Fields() {
			if ea.typeCanReach(field.Type(), local, seen) {
				return true
			}
		}
		return false
	case *types.Interface:
		if ea.worlds == nil {
			return true
		}
		world, configured := ea.worlds.implementors(ty)
		open, _ := worldPolicy(world)
		if !configured && (open || t.Empty()) {
			return true
		}
		return slices.ContainsFunc(world, func(impl types.Type) bool {
			return ea.typeCanReach(impl, local, seen)
		})
	default:
		return false
	}
}

func (ea *effectAnalyzer) callMayWrite(e ast.Expr, local types.Object) bool {
	if ea.effects(e).calls == 0 {
		return false
	}
	info := ea.pkg.Info
	reaches := func(arg ast.Expr, ty types.Type, implicitAddr bool) bool {
		if u, ok := ast.Unparen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
			arg, implicitAddr = u.X, true
		}
		if implicitAddr {
			if id, ok := ast.Unparen(arg).(*ast.Ident); ok && local != nil {
				obj := info.Uses[id]
				return obj == local || ea.typeCanReach(obj.Type(), local, map[types.Type]bool{})
			}
		}
		return ea.typeCanReach(ty, local, map[types.Type]bool{})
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
			found = reaches(c.Args[0], info.TypeOf(c.Args[0]), false)
			return !found
		}
		if _, sel := calleeFunc(info, c.Fun); sel != nil {
			if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				addr, _ := recvMode(info, sel)
				recvTy := s.Obj().Type().(*types.Signature).Recv().Type()
				if types.IsInterface(s.Recv()) {
					recvTy = s.Recv()
				}
				found = reaches(sel.X, recvTy, addr)
			}
		}
		for _, arg := range c.Args {
			found = found || reaches(arg, info.TypeOf(arg), false)
		}
		return !found
	})
	return found
}

// Each independent scalar read can observe any boundary between sibling calls.
func (fb *funcBuilder) orderedOperands(es []ast.Expr) ([]ir.Operand, error) {
	vals := make([]ir.Operand, len(es))
	var calls []int
	slots := make(map[int]ir.Local)
	if len(es) > 1 {
		calls = make([]int, len(es))
		reads := make([]bool, len(es))
		total := 0
		for i, e := range es {
			fx := fb.order.effects(e)
			calls[i], reads[i] = fx.calls, fx.read
			total += fx.calls
		}
		for i, e := range es {
			if !reads[i] || total == calls[i] {
				continue
			}
			if !fb.order.repeatableRead(e) {
				return nil, fmt.Errorf("%s: unsupported evaluation order across calls", fb.l.pos(e))
			}
			if slices.ContainsFunc(calls, func(n int) bool { return n > 1 }) {
				return nil, fmt.Errorf("%s: unsupported evaluation order across nested calls", fb.l.pos(e))
			}
			v, err := fb.evalExpr(e)
			if err != nil {
				return nil, err
			}
			slot := fb.tempLocal(fb.operandType(v))
			slots[i] = slot
			fb.emit(ir.Assign{Origin: fb.at(e), Dst: slot, Src: v})
		}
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
		if len(slots) == 0 || calls[i] == 0 {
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
			dst := fb.allocValue(fb.l.types.boolType())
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

func builtinName(info *types.Info, fun ast.Expr) string {
	if id, ok := ast.Unparen(fun).(*ast.Ident); ok {
		if b, ok := info.Uses[id].(*types.Builtin); ok {
			return b.Name()
		}
	}
	return ""
}
