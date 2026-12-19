// Package evalorder performs intra-function Go evaluation-order and memory
// write interference analysis on type-checked function bodies.
package evalorder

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

// effects summarizes side-effectful calls and addressable memory reads in an expression.
type effects struct {
	calls int
	read  bool
}

// Analyzer owns intra-function evaluation-order interference checks:
// tracking local address captures, expression read/call effects, and potential
// memory writes across source functions, copy, and interface dispatchers.
type Analyzer struct {
	pkg            *frontend.Package
	worlds         WorldLookup
	addressed      map[types.Object]bool
	cache          map[ast.Expr]effects
	packageStorage bool
	bodies         map[*types.Func]*ast.BlockStmt
	globalAccess   map[*types.Func]bool
}

// New constructs an Analyzer for body, scanning address captures upfront.
func New(pkg *frontend.Package, worlds WorldLookup, body *ast.BlockStmt) *Analyzer {
	a := &Analyzer{
		pkg:       pkg,
		worlds:    worlds,
		addressed: make(map[types.Object]bool),
		cache:     make(map[ast.Expr]effects),
	}
	for source := range pkg.Sources {
		scope := source.Scope()
		if slices.ContainsFunc(scope.Names(), func(name string) bool {
			_, ok := scope.Lookup(name).(*types.Var)
			return ok
		}) {
			a.packageStorage = true
			break
		}
	}
	a.scanAddressed(body)
	return a
}

func (a *Analyzer) scanAddressed(body *ast.BlockStmt) {
	info := a.pkg.Info
	ast.Inspect(body, func(n ast.Node) bool {
		var e ast.Expr
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				e = x.X
			}
		case *ast.SelectorExpr:
			if addr, _ := frontend.RecvMode(info, x); addr {
				e = x.X
			}
		case *ast.SliceExpr:
			if _, arr := info.TypeOf(x.X).Underlying().(*types.Array); arr {
				e = x.X
			}
		}
		if e == nil {
			return true
		}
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
		return true
	})
}

func (a *Analyzer) pos(n ast.Node) token.Position {
	return a.pkg.Fset.PositionFor(n.Pos(), false)
}

// effects returns the memoized call count and addressable-read flag for e.
func (a *Analyzer) effects(e ast.Expr) effects {
	if fx, ok := a.cache[e]; ok {
		return fx
	}
	var fx effects
	info := a.pkg.Info
	ast.Inspect(e, func(n ast.Node) bool {
		if child, ok := n.(ast.Expr); ok && child != e {
			sub := a.effects(child)
			fx.calls += sub.calls
			fx.read = fx.read || sub.read
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			if a.isStatefulCall(x) {
				fx.calls++
			}
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				if _, ok := ast.Unparen(x.X).(*ast.Ident); ok {
					return false
				}
			}
		case *ast.Ident:
			obj := info.Uses[x]
			v, isVar := obj.(*types.Var)
			isGlobal := isVar && v.Pkg() != nil && v.Parent() == v.Pkg().Scope()
			fx.read = fx.read || a.addressed[obj] || isGlobal
		case *ast.StarExpr:
			fx.read = true
		case *ast.IndexExpr:
			switch info.TypeOf(x.X).Underlying().(type) {
			case *types.Pointer, *types.Slice:
				fx.read = true
			}
		case *ast.SelectorExpr:
			sel := info.Selections[x]
			if sel == nil {
				return true
			}
			if sel.Kind() != types.MethodVal {
				fx.read = fx.read || sel.Indirect()
				return true
			}
			addr, deref := frontend.RecvMode(info, x)
			if _, local := ast.Unparen(x.X).(*ast.Ident); local && addr && !sel.Indirect() {
				return false
			}
			fx.read = fx.read || deref || len(sel.Index()) > 1 && sel.Indirect()
		}
		return true
	})
	a.cache[e] = fx
	return fx
}

// repeatableRead reports whether e can be safely re-evaluated across sibling call boundaries.
func (a *Analyzer) repeatableRead(e ast.Expr) bool {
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

// OperandPlan describes the call boundary and snapshot decision at one operand.
type OperandPlan struct {
	Snapshot bool
	HasCall  bool
}

// PlanOperands checks which independent reads can be sampled between sibling
// calls. The plan is nil when no operand makes a stateful call. On error the
// plan covers only the operands before the rejected one, so callers can
// snapshot those first and keep their lowering errors ahead of this one.
func (a *Analyzer) PlanOperands(es []ast.Expr) ([]OperandPlan, error) {
	if len(es) < 2 {
		return nil, nil
	}
	total := 0
	nested := false
	for _, e := range es {
		fx := a.effects(e)
		total += fx.calls
		nested = nested || fx.calls > 1
	}
	if total == 0 {
		return nil, nil
	}
	plan := make([]OperandPlan, len(es))
	for i, e := range es {
		fx := a.effects(e)
		plan[i].HasCall = fx.calls > 0
		if !fx.read || total == fx.calls {
			continue
		}
		switch {
		case !a.repeatableRead(e):
			return plan[:i], fmt.Errorf("%s: unsupported evaluation order across calls", a.pos(e))
		case nested:
			return plan[:i], fmt.Errorf("%s: unsupported evaluation order across nested calls", a.pos(e))
		}
		plan[i].Snapshot = true
	}
	return plan, nil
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
	if rhs != nil && a.effects(rhs).calls > 0 && a.effects(lhs).read {
		return fmt.Errorf("%s: unsupported compound assignment evaluation order", a.pos(n))
	}
	return nil
}

// CheckReceiver rejects method calls whose arguments may interfere with receiver evaluation.
func (a *Analyzer) CheckReceiver(recvSel *ast.SelectorExpr, args []ast.Expr) error {
	recv := recvSel.X
	sel := a.pkg.Info.Selections[recvSel]
	addr, deref := frontend.RecvMode(a.pkg.Info, recvSel)
	if (sel.Indirect() && len(sel.Index()) > 1 || !addr && (deref || a.effects(recv).read)) &&
		slices.ContainsFunc(args, func(arg ast.Expr) bool { return a.effects(arg).calls > 0 }) {
		return fmt.Errorf("%s: unsupported receiver evaluation order", a.pos(recv))
	}
	return nil
}

// CheckAssign checks reads used to locate destinations against calls in other operands.
func (a *Analyzer) CheckAssign(targets, rhs []ast.Expr) error {
	info := a.pkg.Info
	var operands []ast.Expr
	// Follow the address calculation down to each value that the lowerer snapshots.
	var destination func(ast.Expr)
	destination = func(e ast.Expr) {
		switch x := ast.Unparen(e).(type) {
		case *ast.StarExpr:
			operands = append(operands, x.X)
		case *ast.SelectorExpr:
			if sel := info.Selections[x]; sel != nil {
				if sel.Indirect() {
					operands = append(operands, x.X)
				}
				destination(x.X)
			}
		case *ast.IndexExpr:
			switch info.TypeOf(x.X).Underlying().(type) {
			case *types.Slice, *types.Pointer:
				operands = append(operands, x.X)
			default:
				destination(x.X)
			}
			operands = append(operands, x.Index)
		}
	}
	for _, lhs := range targets {
		destination(lhs)
	}
	if len(operands) == 0 {
		return nil
	}
	left := len(operands)
	operands = append(operands, rhs...)
	for i, read := range operands {
		if !a.effects(read).read {
			continue
		}
		var local types.Object
		if id, ok := ast.Unparen(read).(*ast.Ident); ok {
			local = info.Uses[id]
		}
		// An addressable read can alias state reached by a callee without any arguments.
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
	if frontend.BuiltinName(info, c.Fun) == "copy" {
		return true
	}
	f, sel := frontend.CalleeFunc(info, c.Fun)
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
	if a.effects(e).calls == 0 {
		return false
	}
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if found || !ok {
			return !found
		}
		found = a.callExprMayWrite(c, local)
		return !found
	})
	return found
}

// A callee can reach an addressable read without an argument by following package state.
func (a *Analyzer) calleeUsesGlobals(f *types.Func) bool {
	if f == nil {
		return true
	}
	if a.bodies == nil {
		a.bodies = make(map[*types.Func]*ast.BlockStmt)
		a.globalAccess = make(map[*types.Func]bool)
		for _, file := range a.pkg.Files {
			for _, decl := range file.Decls {
				if fd, ok := decl.(*ast.FuncDecl); ok {
					if fn, ok := a.pkg.Info.Defs[fd.Name].(*types.Func); ok {
						a.bodies[fn.Origin()] = fd.Body
					}
				}
			}
		}
	}
	root := f.Origin()
	if uses, ok := a.globalAccess[root]; ok {
		return uses
	}
	uses := a.reachesGlobal(root)
	a.globalAccess[root] = uses
	return uses
}

func (a *Analyzer) reachesGlobal(root *types.Func) bool {
	pending := []*types.Func{root}
	seen := make(map[*types.Func]bool)
	for len(pending) > 0 {
		fn := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if seen[fn] {
			continue
		}
		seen[fn] = true
		body := a.bodies[fn]
		if body == nil {
			return true
		}
		for n := range ast.Preorder(body) {
			switch x := n.(type) {
			case *ast.Ident:
				v, ok := a.pkg.Info.Uses[x].(*types.Var)
				if ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
					return true
				}
			case *ast.CallExpr:
				if a.pkg.Info.Types[x.Fun].IsType() || frontend.BuiltinName(a.pkg.Info, x.Fun) != "" {
					continue
				}
				next, _ := frontend.CalleeFunc(a.pkg.Info, x.Fun)
				if next == nil {
					return true
				}
				pending = append(pending, next.Origin())
			}
		}
	}
	return false
}

func (a *Analyzer) callExprMayWrite(c *ast.CallExpr, local types.Object) bool {
	info := a.pkg.Info
	if info.Types[c.Fun].IsType() {
		return false
	}
	if frontend.BuiltinName(info, c.Fun) == "copy" && len(c.Args) > 0 {
		return a.argReaches(c.Args[0], info.TypeOf(c.Args[0]), false, local)
	}
	f, sel := frontend.CalleeFunc(info, c.Fun)
	if a.packageStorage && a.isStatefulCall(c) && a.calleeUsesGlobals(f) {
		return true
	}
	if sel != nil {
		if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			addr, _ := frontend.RecvMode(info, sel)
			recvTy := s.Obj().Type().(*types.Signature).Recv().Type()
			if types.IsInterface(s.Recv()) {
				recvTy = s.Recv()
			}
			if a.argReaches(sel.X, recvTy, addr, local) {
				return true
			}
		}
	}
	for _, arg := range c.Args {
		if a.argReaches(arg, info.TypeOf(arg), false, local) {
			return true
		}
	}
	return false
}

func (a *Analyzer) argReaches(arg ast.Expr, ty types.Type, implicitAddr bool, local types.Object) bool {
	if u, ok := ast.Unparen(arg).(*ast.UnaryExpr); ok && u.Op == token.AND {
		arg, implicitAddr = u.X, true
	}
	if implicitAddr {
		if id, ok := ast.Unparen(arg).(*ast.Ident); ok && local != nil {
			obj := a.pkg.Info.Uses[id]
			return obj == local || a.typeCanReach(obj.Type(), local, map[types.Type]bool{})
		}
	}
	return a.typeCanReach(ty, local, map[types.Type]bool{})
}
