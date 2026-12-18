// Package eval_order performs intra-function Go evaluation-order and memory
// write interference analysis on type-checked function bodies.
package eval_order

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
)

// WorldLookup reports known concrete implementors for an interface type.
// When open is true, unknown implementors may exist outside the returned slice.
type WorldLookup interface {
	Implementors(iface types.Type) (impls []types.Type, open bool)
}

// Effects summarizes side-effectful calls and addressable memory reads in an expression.
type Effects struct {
	Calls int
	Read  bool
}

// Analyzer owns intra-function evaluation-order interference checks:
// tracking local address captures, expression read/call effects, and potential
// memory writes across source functions, copy, and interface dispatchers.
type Analyzer struct {
	pkg       *frontend.TypedPackage
	worlds    WorldLookup
	addressed map[types.Object]bool
	cache     map[ast.Expr]Effects
}

// New constructs an Analyzer for body, scanning address captures upfront.
func New(pkg *frontend.TypedPackage, worlds WorldLookup, body *ast.BlockStmt) *Analyzer {
	a := &Analyzer{
		pkg:       pkg,
		worlds:    worlds,
		addressed: make(map[types.Object]bool),
		cache:     make(map[ast.Expr]Effects),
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
			if addr, _ := RecvMode(info, x); addr {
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
				a.addressed[info.Uses[id]] = true
			}
		}
		return true
	})
	return a
}

// RecvMode reports whether a method call on sel takes the address of its
// receiver (pointer method on a value) or dereferences it (value method on a pointer).
func RecvMode(info *types.Info, sel *ast.SelectorExpr) (addr, deref bool) {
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

// BuiltinName returns the Go builtin name if fun refers to a predeclared builtin.
func BuiltinName(info *types.Info, fun ast.Expr) string {
	if id, ok := ast.Unparen(fun).(*ast.Ident); ok {
		if b, ok := info.Uses[id].(*types.Builtin); ok {
			return b.Name()
		}
	}
	return ""
}

// CalleeFunc resolves a static function or method expression, unwrapping generic instantiation indices.
func CalleeFunc(info *types.Info, fun ast.Expr) (*types.Func, *ast.SelectorExpr) {
	switch x := ast.Unparen(fun).(type) {
	case *ast.IndexExpr:
		return CalleeFunc(info, x.X)
	case *ast.IndexListExpr:
		return CalleeFunc(info, x.X)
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

func (a *Analyzer) pos(n ast.Node) token.Position {
	return a.pkg.Fset.PositionFor(n.Pos(), false)
}

// Effects returns the memoized call count and addressable-read flag for e.
func (a *Analyzer) Effects(e ast.Expr) Effects {
	if fx, ok := a.cache[e]; ok {
		return fx
	}
	var fx Effects
	info := a.pkg.Info
	ast.Inspect(e, func(n ast.Node) bool {
		if child, ok := n.(ast.Expr); ok && child != e {
			sub := a.Effects(child)
			fx.Calls += sub.Calls
			fx.Read = fx.Read || sub.Read
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if a.isStatefulCall(x) {
				fx.Calls++
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if _, ok := ast.Unparen(x.X).(*ast.Ident); ok {
					return false
				}
			}
		case *ast.Ident:
			fx.Read = fx.Read || a.addressed[info.Uses[x]]
		case *ast.StarExpr:
			fx.Read = true
		case *ast.IndexExpr:
			switch info.TypeOf(x.X).Underlying().(type) {
			case *types.Pointer, *types.Slice:
				fx.Read = true
			}
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil {
				if sel.Kind() == types.MethodVal {
					addr, deref := RecvMode(info, x)
					if _, local := ast.Unparen(x.X).(*ast.Ident); local && addr && !sel.Indirect() {
						return false
					}
					fx.Read = fx.Read || deref || len(sel.Index()) > 1 && sel.Indirect()
				} else {
					fx.Read = fx.Read || sel.Indirect()
				}
			}
		}
		return true
	})
	a.cache[e] = fx
	return fx
}

// RepeatableRead reports whether e can be safely re-evaluated across sibling call boundaries.
func (a *Analyzer) RepeatableRead(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return true
	case *ast.IndexExpr:
		_, local := ast.Unparen(x.X).(*ast.Ident)
		_, arr := a.pkg.Info.TypeOf(x.X).Underlying().(*types.Array)
		return local && arr && a.pkg.Info.Types[x.Index].Value != nil
	default:
		return false
	}
}

// AddressedIn returns the earliest-declared address-taken variable in [start, end), if any.
func (a *Analyzer) AddressedIn(start, end token.Pos) types.Object {
	var hit types.Object
	for v := range a.addressed {
		if v.Pos() >= start && v.Pos() < end && (hit == nil || v.Pos() < hit.Pos()) {
			hit = v
		}
	}
	return hit
}

// CheckUpdate rejects compound assignments whose RHS calls may interfere with LHS reads.
func (a *Analyzer) CheckUpdate(n ast.Node, lhs, rhs ast.Expr) error {
	if rhs != nil && a.Effects(rhs).Calls > 0 && a.Effects(lhs).Read {
		return fmt.Errorf("%s: unsupported compound assignment evaluation order", a.pos(n))
	}
	return nil
}

// CheckReceiver rejects method calls whose arguments may interfere with receiver evaluation.
func (a *Analyzer) CheckReceiver(recvSel *ast.SelectorExpr, args []ast.Expr) error {
	recv := recvSel.X
	sel := a.pkg.Info.Selections[recvSel]
	addr, deref := RecvMode(a.pkg.Info, recvSel)
	if (sel.Indirect() && len(sel.Index()) > 1 || !addr && (deref || a.Effects(recv).Read)) &&
		slices.ContainsFunc(args, func(arg ast.Expr) bool { return a.Effects(arg).Calls > 0 }) {
		return fmt.Errorf("%s: unsupported receiver evaluation order", a.pos(recv))
	}
	return nil
}

// CheckAssign checks reads used to locate destinations against calls in other operands.
func (a *Analyzer) CheckAssign(targets, rhs []ast.Expr) error {
	info := a.pkg.Info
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
		if !a.Effects(read).Read {
			continue
		}
		var local types.Object
		if id, ok := ast.Unparen(read).(*ast.Ident); ok {
			local = info.Uses[id]
		}
		for j, other := range operands {
			if i != j && (i < left || j < left) && a.callMayWrite(other, local) {
				return fmt.Errorf("%s: unsupported assignment evaluation order", a.pos(read))
			}
		}
	}
	return nil
}

func (a *Analyzer) isStatefulCall(c *ast.CallExpr) bool {
	info := a.pkg.Info
	if BuiltinName(info, c.Fun) == "copy" {
		return true
	}
	f, sel := CalleeFunc(info, c.Fun)
	if sel != nil && info.Selections[sel] != nil && types.IsInterface(info.TypeOf(sel.X)) {
		return true
	}
	return f != nil && a.pkg.Sources[f.Pkg()]
}

func (a *Analyzer) typeCanReach(ty types.Type, local types.Object, seen map[types.Type]bool) bool {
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
		return local == nil || types.Identical(t.Elem(), local.Type()) || a.typeCanReach(t.Elem(), local, seen)
	case *types.Array:
		return t.Len() > 0 && a.typeCanReach(t.Elem(), local, seen)
	case *types.Struct:
		for field := range t.Fields() {
			if a.typeCanReach(field.Type(), local, seen) {
				return true
			}
		}
		return false
	case *types.Interface:
		if a.worlds == nil {
			return true
		}
		world, open := a.worlds.Implementors(ty)
		if open {
			return true
		}
		return slices.ContainsFunc(world, func(impl types.Type) bool {
			return a.typeCanReach(impl, local, seen)
		})
	default:
		return false
	}
}

func (a *Analyzer) callMayWrite(e ast.Expr, local types.Object) bool {
	if a.Effects(e).Calls == 0 {
		return false
	}
	info := a.pkg.Info
	reaches := func(arg ast.Expr, ty types.Type, implicitAddr bool) bool {
		if u, ok := ast.Unparen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
			arg, implicitAddr = u.X, true
		}
		if implicitAddr {
			if id, ok := ast.Unparen(arg).(*ast.Ident); ok && local != nil {
				obj := info.Uses[id]
				return obj == local || a.typeCanReach(obj.Type(), local, map[types.Type]bool{})
			}
		}
		return a.typeCanReach(ty, local, map[types.Type]bool{})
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
		if BuiltinName(info, c.Fun) == "copy" && len(c.Args) > 0 {
			found = reaches(c.Args[0], info.TypeOf(c.Args[0]), false)
			return !found
		}
		if _, sel := CalleeFunc(info, c.Fun); sel != nil {
			if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
				addr, _ := RecvMode(info, sel)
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
