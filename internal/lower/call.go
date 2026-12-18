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

func isSyncMutexOp(f *types.Func) bool {
	if f == nil || f.Pkg() == nil || f.Pkg().Path() != "sync" {
		return false
	}
	sig, ok := f.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return false
	}
	recv := sig.Recv().Type()
	if ptr, ok := recv.(*types.Pointer); ok {
		recv = ptr.Elem()
	}
	named, ok := recv.(*types.Named)
	if !ok {
		return false
	}
	switch named.Obj().Name() {
	case "Mutex":
		return f.Name() == "Lock" || f.Name() == "Unlock"
	case "RWMutex":
		switch f.Name() {
		case "Lock", "Unlock", "RLock", "RUnlock":
			return true
		}
	}
	return false
}

// A value receiver only needs the traps from taking its address. A pointer
// receiver must also be checked for nil when the mutex method executes.
func (fb *funcBuilder) evalMutexReceiver(c *ast.CallExpr, sel *ast.SelectorExpr) (ir.Operand, error) {
	selection := fb.l.pkg.Info.Selections[sel]
	if selection == nil || selection.Kind() != types.MethodVal {
		return nil, fmt.Errorf("%s: unsupported mutex method expression", fb.l.pos(c))
	}
	if addr, _ := recvMode(fb.l.pkg.Info, sel); addr && len(selection.Index()) == 1 {
		p, err := fb.place(sel.X)
		if err != nil {
			return nil, err
		}
		fb.placeTraps(sel.X, p)
		return nil, nil
	}
	want := selection.Obj().Type().(*types.Signature).Recv().Type()
	return fb.evalReceiver(c, sel, want)
}

func errorConstructor(f *types.Func) bool {
	if f == nil || f.Pkg() == nil || f.Pkg().Scope().Lookup(f.Name()) != f {
		return false
	}
	return f.Pkg().Path() == "errors" && f.Name() == "New" || f.Pkg().Path() == "fmt" && f.Name() == "Errorf"
}

// Error constructors expose nilness only. Keep the payload distinct from every source type.
func opaqueErrorType() *types.Named {
	t := types.NewNamed(types.NewTypeName(token.NoPos, nil, "$opaqueError", nil), types.Typ[types.Bool], nil)
	recv := types.NewVar(token.NoPos, nil, "", t)
	result := types.NewVar(token.NoPos, nil, "", types.Typ[types.String])
	t.AddMethod(types.NewFunc(token.NoPos, nil, "Error", types.NewSignatureType(recv, nil, nil, nil, types.NewTuple(result), false)))
	return t
}

func (fb *funcBuilder) lowerError(c *ast.CallExpr, f *types.Func) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	if f.Pkg().Path() == "fmt" {
		if _, multi := info.TypeOf(c.Args[0]).(*types.Tuple); multi {
			return nil, fmt.Errorf("%s: unsupported multi-result formatting call", fb.l.pos(c))
		}
		for _, arg := range c.Args[1:] {
			ty := info.TypeOf(arg)
			if safeFormatArg(ty) || info.Types[arg].IsNil() {
				continue
			}
			if types.Identical(ty, types.Universe.Lookup("error").Type()) {
				world, _ := fb.l.types.worlds.implementors(ty)
				// The inferred world includes both the named type and its pointer.
				if len(world) == 2 && slices.Contains(world, types.Type(fb.l.opaqueError)) {
					continue
				}
			}
			return nil, fmt.Errorf("%s: unsupported formatting of %s: may invoke user methods", fb.l.pos(arg), ty)
		}
	}
	if _, err := fb.exprList(c.Args); err != nil {
		return nil, err
	}
	payload, err := fb.l.types.lower(fb.l.opaqueError)
	if err != nil {
		return nil, err
	}
	v, err := fb.coerceAt(c, ir.Const{Type: payload, Bool: true}, info.TypeOf(c))
	return []ir.Operand{v}, err
}

func isPanicFormatCall(f *types.Func) bool {
	if f == nil || f.Pkg() == nil {
		return false
	}
	switch f.Pkg().Path() {
	case "fmt":
		switch f.Name() {
		case "Sprintf", "Sprint", "Errorf":
			return true
		}
	case "errors":
		return f.Name() == "New"
	case "strconv":
		switch f.Name() {
		case "Itoa", "FormatInt", "FormatUint", "FormatBool":
			return true
		}
	}
	return false
}

// shortcut: reject aggregates until recursive fmt method dispatch is modeled.
func safeFormatArg(t types.Type) bool {
	for _, name := range []string{"String", "Error", "Format", "GoString"} {
		if method, _, _ := types.LookupFieldOrMethod(t, false, nil, name); method != nil {
			return false
		}
	}
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	_, scalar := t.Underlying().(*types.Basic)
	return scalar
}

// Selection and lowering must visit the same operands in the same order.
func panicOperands(pkg *frontend.TypedPackage, expr ast.Expr) ([]ast.Expr, error) {
	info := pkg.Info
	var operands []ast.Expr
	var collect func(ast.Expr) error
	collect = func(expr ast.Expr) error {
		expr = ast.Unparen(expr)
		switch e := expr.(type) {
		case *ast.BinaryExpr:
			if e.Op == token.ADD && isString(info.TypeOf(e)) {
				if err := collect(e.X); err != nil {
					return err
				}
				return collect(e.Y)
			}
		case *ast.CallExpr:
			if info.Types[e.Fun].IsType() && len(e.Args) == 1 && isString(info.TypeOf(e)) {
				return collect(e.Args[0])
			}
			f, _ := calleeFunc(info, e.Fun)
			if isPanicFormatCall(f) {
				for _, arg := range e.Args {
					if f.Pkg().Path() == "fmt" && !safeFormatArg(info.TypeOf(arg)) {
						return fmt.Errorf("%s: unsupported panic formatting of %s: may invoke user methods", pkg.Fset.PositionFor(arg.Pos(), false), info.TypeOf(arg))
					}
					if err := collect(arg); err != nil {
						return err
					}
				}
				return nil
			}
		}
		operands = append(operands, expr)
		return nil
	}
	if err := collect(expr); err != nil {
		return nil, err
	}
	return operands, nil
}

func calleeFunc(info *types.Info, fun ast.Expr) (*types.Func, *ast.SelectorExpr) {
	switch x := ast.Unparen(fun).(type) {
	case *ast.IndexExpr:
		return calleeFunc(info, x.X)
	case *ast.IndexListExpr:
		return calleeFunc(info, x.X)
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

func (fb *funcBuilder) callee(c *ast.CallExpr) (*types.Func, *ast.SelectorExpr) {
	info := fb.l.pkg.Info
	f, sel := calleeFunc(info, c.Fun)
	if f != nil && f.Type().(*types.Signature).TypeParams().Len() > 0 {
		if target := fb.l.targets[info.TypeOf(c.Fun)]; target != nil {
			f = target
		}
	}
	return f, sel
}

func (fb *funcBuilder) call(c *ast.CallExpr) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	if info.Types[c.Fun].IsType() {
		return fb.lowerConversion(c)
	}
	if builtin := builtinName(info, c.Fun); builtin != "" {
		return fb.lowerBuiltin(c, builtin)
	}
	f, sel := fb.callee(c)
	if errorConstructor(f) {
		return fb.lowerError(c, f)
	}
	if isSyncMutexOp(f) {
		ptr, err := fb.evalMutexReceiver(c, sel)
		if err != nil {
			return nil, err
		}
		if ptr != nil {
			fb.nilTrap(c, ptr)
		}
		return nil, nil
	}
	if f == nil {
		return nil, fmt.Errorf("%s: unsupported call target", fb.l.pos(c))
	}
	// A false premise in an ordinary call panics, as it does in Go.
	if intrinsic(f) == "Assume" {
		if len(c.Args) != 1 {
			return nil, fmt.Errorf("%s: Assume requires one bool argument", fb.l.pos(c))
		}
		v, err := fb.evalExpr(c.Args[0])
		if err != nil {
			return nil, err
		}
		bad := fb.emitEval(c, ir.OpNot, fb.l.types.boolType(), v)
		fb.emit(ir.Trap{Origin: fb.at(c), Kind: ir.TrapPanic, Cond: bad})
		return nil, nil
	}
	if intrinsic(f) != "" || fb.l.isHarnessRoot(f) {
		return nil, fmt.Errorf("%s: %s can only be used as a harness entry point or top-level verification statement", fb.l.pos(c), f.FullName())
	}
	callee, err := fb.callTarget(c, f, sel, false)
	if err != nil {
		return nil, err
	}
	sig := f.Type().(*types.Signature)
	args, err := fb.callArguments(c, sel, sig)
	if err != nil {
		return nil, err
	}
	return fb.emitCall(c, callee, args, sig.Results())
}

func (fb *funcBuilder) lowerConversion(c *ast.CallExpr) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	ty, err := fb.l.types.lower(info.TypeOf(c))
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
	}
	v, err := fb.evalExpr(c.Args[0])
	if err != nil {
		return nil, err
	}
	if isUntypedNil(v) {
		return []ir.Operand{ir.Const{Type: ty}}, nil
	}
	if _, ok := fb.l.types.base(ty).(ir.InterfaceType); ok {
		v, err = fb.coerceAt(c, v, info.TypeOf(c))
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		return []ir.Operand{v}, nil
	}
	switch fb.l.types.base(ty).(type) {
	case ir.IntType, ir.BoolType, ir.StringType:
	default:
		return nil, fmt.Errorf("%s: unsupported conversion", fb.l.pos(c))
	}
	return []ir.Operand{fb.emitEval(c, ir.OpConvert, ty, v)}, nil
}

func (fb *funcBuilder) lowerBuiltin(c *ast.CallExpr, builtin string) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	switch builtin {
	case "min", "max":
		args, err := fb.exprList(c.Args)
		if err != nil {
			return nil, err
		}
		ty := fb.operandType(args[0])
		best := fb.tempLocal(ty)
		assign := func(v ir.Operand) ir.Assign { return ir.Assign{Origin: fb.at(c), Dst: best, Src: v} }
		fb.emit(assign(args[0]))
		op := ir.OpLt
		if builtin == "max" {
			op = ir.OpGt
		}
		for _, next := range args[1:] {
			better := fb.emitEval(c, op, fb.l.types.boolType(), next, fb.load(c, ty, best))
			fb.emitIf(c, better, ir.Block{assign(next)}, nil)
		}
		return []ir.Operand{fb.load(c, ty, best)}, nil
	case "len", "cap":
		argTy := info.TypeOf(c.Args[0])
		if _, ok := argTy.Underlying().(*types.Slice); !ok && !(builtin == "len" && isString(argTy)) {
			return nil, fmt.Errorf("%s: unsupported nonconstant %s of %s", fb.l.pos(c), builtin, argTy)
		}
		value, err := fb.evalExpr(c.Args[0])
		if err != nil {
			return nil, err
		}
		if builtin == "cap" {
			if _, err := fb.requireSlice(c.Args[0], value); err != nil {
				return nil, err
			}
		}
		ty, err := fb.l.types.lower(info.TypeOf(c))
		if err != nil {
			return nil, err
		}
		return []ir.Operand{fb.emitEval(c, ir.Op(builtin), ty, value)}, nil
	case "panic":
		operands, err := panicOperands(fb.l.pkg, c.Args[0])
		if err != nil {
			return nil, err
		}
		for _, arg := range operands {
			if _, err := fb.evalExpr(arg); err != nil {
				return nil, err
			}
		}
		fb.emit(ir.Trap{Origin: fb.at(c), Kind: ir.TrapPanic, Cond: ir.Const{Type: fb.l.types.boolType(), Bool: true}})
		return nil, nil
	case "make":
		return fb.lowerMake(c)
	case "copy":
		args, err := fb.orderedOperands(c.Args)
		if err != nil {
			return nil, err
		}
		for i, arg := range args {
			if _, err := fb.requireSlice(c.Args[i], arg); err != nil {
				return nil, err
			}
		}
		dst := fb.allocValue(fb.l.types.int64Type())
		fb.emit(ir.Call{Origin: fb.at(c), Callee: ir.Callee{Kind: ir.CalleeBuiltin, Name: "copy"}, Args: args, Dsts: []ir.ValueID{dst}})
		return []ir.Operand{ir.Value{ID: dst}}, nil
	default:
		return nil, fmt.Errorf("%s: unsupported call target", fb.l.pos(c))
	}
}

func (fb *funcBuilder) callTarget(c *ast.CallExpr, f *types.Func, sel *ast.SelectorExpr, deferred bool) (ir.Callee, error) {
	info := fb.l.pkg.Info
	selection := info.Selections[sel]
	if selection != nil && selection.Kind() != types.MethodVal {
		return ir.Callee{}, fmt.Errorf("%s: unsupported method selection", fb.l.pos(sel))
	}
	iface := selection != nil && types.IsInterface(info.TypeOf(sel.X))

	sig := f.Type().(*types.Signature)
	if sig.Variadic() && (f.Pkg() == fb.l.pkg.Pkg || iface) {
		return ir.Callee{}, fmt.Errorf("%s: variadic call to %s requires packing arguments into a callee slice (#8)", fb.l.pos(c), f.FullName())
	}
	external := f.Pkg() != nil && f.Pkg() != fb.l.pkg.Pkg
	if deferred && external {
		external = f.Pkg().Path() != fb.l.pkg.Pkg.Path()
	}
	var callee ir.Callee
	switch {
	case iface:
		var err error
		callee, err = fb.l.dispatch(c, selection)
		if err != nil {
			return ir.Callee{}, err
		}
	case fb.l.funcIDs[f.Origin()] != 0:
		callee = ir.Callee{Kind: ir.CalleeFunc, Func: fb.l.funcIDs[f.Origin()]}
	case !deferred && f.Pkg() != nil && f.Pkg().Path() == "math/bits":
		callee = ir.Callee{Kind: ir.CalleeIntrinsic, Name: "bits." + f.Name()}
		if _, ok := ir.BitsSignature(callee.Name); !ok {
			callee = ir.Callee{Kind: ir.CalleeExtern, Name: callName(fb.l.pkg, f)}
		}
	case external:
		callee = ir.Callee{Kind: ir.CalleeExtern, Name: callName(fb.l.pkg, f)}
	case deferred:
		return ir.Callee{}, fmt.Errorf("%s: unsupported deferred call to %s", fb.l.pos(c), f.FullName())
	default:
		return ir.Callee{}, fmt.Errorf("%s: unsupported call to %s", fb.l.pos(c), f.FullName())
	}

	if callee.Kind == ir.CalleeIface || callee.Kind == ir.CalleeExtern {
		if (fb.l.rootMode == rootHarness || fb.l.rootMode == rootHarnessCallee) && callee.Func == 0 {
			return ir.Callee{}, fmt.Errorf("%s: Go harness requires a modeled body for %s", fb.l.pos(c), f.FullName())
		}
		callee.Contract = fb.l.contractIDs[f.Origin()]
	}
	return callee, nil
}

func (fb *funcBuilder) callArguments(c *ast.CallExpr, recvSel *ast.SelectorExpr, sig *types.Signature) ([]ir.Operand, error) {
	args := []ir.Operand{}
	if fb.l.pkg.Info.Selections[recvSel] != nil {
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
	last := sig.Params().Len() - 1
	for i, v := range vs {
		t := sig.Params().At(min(i, last)).Type()
		if sig.Variadic() && i >= last && !c.Ellipsis.IsValid() {
			t = t.(*types.Slice).Elem()
		}
		vs[i], err = fb.coerceAt(c, v, t)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
	}
	return append(args, vs...), nil
}

func (fb *funcBuilder) emitCall(c *ast.CallExpr, callee ir.Callee, args []ir.Operand, resultsTy *types.Tuple) ([]ir.Operand, error) {
	if callee.Kind == ir.CalleeIface {
		fb.nilTrap(c, args[0])
	}

	dsts := make([]ir.ValueID, resultsTy.Len())
	results := make([]ir.Operand, len(dsts))
	for i := range dsts {
		ty, err := fb.l.types.lower(resultsTy.At(i).Type())
		if err != nil {
			return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
		}
		dsts[i] = fb.allocValue(ty)
		results[i] = ir.Value{ID: dsts[i]}
	}
	fb.emit(ir.Call{Origin: fb.at(c), Callee: callee, Args: args, Dsts: dsts})
	return results, nil
}

// Defer captures arguments now and invokes the call during unwinding.
func (fb *funcBuilder) prepareDeferredCall(s *ast.DeferStmt) (func() error, error) {
	c := s.Call
	f, sel := fb.callee(c)
	if f == nil {
		return nil, fmt.Errorf("%s: unsupported deferred call target", fb.l.pos(c))
	}
	if intrinsic(f) != "" || fb.l.isHarnessRoot(f) {
		return nil, fmt.Errorf("%s: unsupported deferred call to %s", fb.l.pos(c), f.FullName())
	}
	callee, err := fb.callTarget(c, f, sel, true)
	if err != nil {
		return nil, err
	}
	sig := f.Type().(*types.Signature)
	args, err := fb.callArguments(c, sel, sig)
	if err != nil {
		return nil, err
	}
	saved := make([]ir.Local, len(args))
	for i, arg := range args {
		saved[i] = fb.tempLocal(fb.operandType(arg))
		fb.emit(ir.Assign{Origin: fb.at(s), Dst: saved[i], Src: arg})
	}
	return func() error {
		values := make([]ir.Operand, len(saved))
		for i, loc := range saved {
			values[i] = fb.load(c, fb.fn.Locals[loc.Local].Type, loc)
		}
		_, err := fb.emitCall(c, callee, values, sig.Results())
		return err
	}, nil
}

func (fb *funcBuilder) evalReceiver(c *ast.CallExpr, recvSel *ast.SelectorExpr, want types.Type) (ir.Operand, error) {
	ty, err := fb.l.types.lower(want)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", fb.l.pos(c), err)
	}
	if err := fb.order.checkReceiver(recvSel, c.Args); err != nil {
		return nil, err
	}
	recv := recvSel.X
	sel := fb.l.pkg.Info.Selections[recvSel]
	if path := sel.Index()[:len(sel.Index())-1]; len(path) > 0 {
		base, err := fb.aggregateBase(recv)
		if err != nil {
			return nil, err
		}
		base, t, err := fb.selectionPath(c, base, sel.Recv(), path)
		if err != nil {
			return nil, err
		}
		return fb.adaptReceiver(c, base, t, want)
	}
	addr, deref := recvMode(fb.l.pkg.Info, recvSel)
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

func (b *irBuilder) adaptReceiver(n ast.Node, base ir.Place, t, want types.Type) (ir.Operand, error) {
	ty, err := b.l.types.lower(want)
	if err != nil {
		return nil, err
	}
	b.placeTraps(n, loweredPlace{Place: base})
	got, err := b.l.types.lower(t)
	if err != nil {
		return nil, err
	}
	if got == ty {
		return b.load(n, ty, base), nil
	}
	if _, ok := want.(*types.Pointer); ok {
		dst := b.allocValue(ty)
		b.emit(ir.AddrOf{Origin: b.at(n), Dst: dst, Src: base})
		return ir.Value{ID: dst}, nil
	}
	ptr := b.load(n, got, base)
	b.nilTrap(n, ptr)
	return b.load(n, ty, ir.Deref{Ptr: ptr}), nil
}
