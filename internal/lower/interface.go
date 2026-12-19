package lower

import (
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"slices"

	"github.com/notJoon/tminus/internal/callclosure"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

type dispatchKey struct {
	iface  ir.TypeID
	method int
}

func (tt *typeTable) lowerInterface(t types.Type, iface *types.Interface) (ir.TypeID, error) {
	if other, ok := frontend.IdenticalKey(tt.interfaces, t); ok {
		return tt.interfaces[other], nil
	}
	id := ir.TypeID(len(tt.list))
	tt.interfaces[t] = id
	tt.goTypes[id] = t

	world, configured := tt.worlds.Lookup(t)
	out := ir.InterfaceType{Inferred: !configured, MethodCount: iface.NumMethods()}
	out.Open, out.ExceededLimit = callclosure.WorldPolicy(world)
	if out.Inferred && (iface.Empty() || tt.opaque.Implements(iface)) {
		out.Open, out.ExceededLimit = true, 0
	}
	tt.list = append(tt.list, out)
	if !out.Open {
		for _, impl := range world {
			ty, err := tt.lower(impl)
			if err != nil {
				return 0, err
			}
			out.Implementors = append(out.Implementors, ty)
		}
		tt.list[id] = out
	}
	return id, nil
}

func (tt *typeTable) recordTypeLabel(id ir.TypeID, t types.Type) {
	label := types.TypeString(t, types.RelativeTo(tt.pkg.Pkg))
	if named, ok := tt.list[id].(ir.NamedType); ok && named.Name == label {
		return
	}
	tt.labels[id] = label
}

// finishInterfaces resolves projected method signatures after allocating the
// ordinary type graph, and collects known concrete implementors for open interfaces.
func (tt *typeTable) finishInterfaces() error {
	for i := 0; i < len(tt.list); i++ {
		id := ir.TypeID(i)
		out, ok := tt.list[id].(ir.InterfaceType)
		if !ok {
			continue
		}
		t := tt.goTypes[id]
		if !out.Open {
			target := id
			if named, ok := t.(*types.Named); ok {
				target = tt.named[named]
			}
			tt.recordTypeLabel(target, t)
			for _, impl := range out.Implementors {
				tt.recordTypeLabel(impl, tt.goTypes[impl])
			}
		}
		sites := tt.methods.Sites(t)
		for _, index := range slices.Sorted(maps.Keys(sites)) {
			m, err := tt.lowerMethod(t.Underlying().(*types.Interface).Method(index), index, sites[index])
			if err != nil {
				return err
			}
			out.Methods = append(out.Methods, m)
		}
		tt.list[id] = out
	}
	for t, id := range tt.interfaces {
		iface := tt.list[id].(ir.InterfaceType)
		if !iface.Open {
			continue
		}
		u := t.Underlying().(*types.Interface)
		for concrete, gt := range tt.goTypes {
			if !types.IsInterface(gt) && types.Implements(gt, u) {
				iface.Implementors = append(iface.Implementors, concrete)
			}
		}
		slices.Sort(iface.Implementors)
		tt.list[id] = iface
	}
	return nil
}

func (tt *typeTable) lowerMethod(m *types.Func, index int, site ast.Node) (ir.IfaceMethod, error) {
	method := ir.IfaceMethod{Index: index, Name: m.Name()}
	sig := m.Type().(*types.Signature)
	for _, part := range []struct {
		tuple *types.Tuple
		ids   *[]ir.TypeID
	}{{sig.Params(), &method.Params}, {sig.Results(), &method.Results}} {
		for v := range part.tuple.Variables() {
			ty, err := tt.lower(v.Type())
			if err != nil {
				return ir.IfaceMethod{}, fmt.Errorf("%s: method %s: %w", tt.pos(site), m.Name(), err)
			}
			*part.ids = append(*part.ids, ty)
		}
	}
	return method, nil
}

func (tt *typeTable) canBox(got ir.TypeID, iface ir.InterfaceType) bool {
	if iface.Open {
		return true
	}
	candidates := []ir.TypeID{got}
	if source, ok := tt.base(got).(ir.InterfaceType); ok {
		if source.Open {
			return false
		}
		candidates = source.Implementors
	}
	return len(candidates) > 0 && !slices.ContainsFunc(candidates, func(t ir.TypeID) bool { return !slices.Contains(iface.Implementors, t) })
}

func (tt *typeTable) canWiden(source, target ir.TypeID) bool {
	iface, ok := tt.base(target).(ir.InterfaceType)
	return ok && tt.canBox(source, iface) && types.AssignableTo(tt.goTypes[source], tt.goTypes[target])
}

func (b *irBuilder) equality(n ast.Node, op ir.Op, result ir.TypeID, a, bOp ir.Operand) (ir.Operand, error) {
	left, right := b.operandType(a), b.operandType(bOp)
	if isUntypedNil(a) {
		return b.emitEval(n, op, result, ir.Const{Type: right}, bOp), nil
	}
	if isUntypedNil(bOp) {
		return b.emitEval(n, op, result, a, ir.Const{Type: left}), nil
	}
	tt := &b.l.types
	leftIface, leftIsInterface := tt.base(left).(ir.InterfaceType)
	rightIface, rightIsInterface := tt.base(right).(ir.InterfaceType)
	switch {
	case leftIsInterface && rightIsInterface:
		return nil, fmt.Errorf("%s: comparison between two interface values is unsupported", b.l.pos(n))
	case rightIsInterface:
		a, bOp, left, right, leftIface = bOp, a, right, left, rightIface
	case !leftIsInterface:
		if st, ok := tt.base(left).(ir.StructType); ok {
			return b.structEquality(n, op, result, st, a, bOp)
		}
		return b.emitEval(n, op, result, a, bOp), nil
	}

	concrete, target := tt.goType(right), tt.goType(left)
	if !tt.canBox(right, leftIface) {
		return nil, fmt.Errorf("%s: comparison type %s outside implementors of %s", b.l.pos(n), concrete, target)
	}
	switch tt.base(right).(type) {
	case ir.IntType, ir.BoolType, ir.StringType, ir.PointerType:
	default:
		return nil, fmt.Errorf("%s: unsupported interface payload comparison for %s", b.l.pos(n), concrete)
	}
	match := b.typeIs(n, a, right)
	equal, err := b.shortCircuit(n, match, false, func() (ir.Operand, error) {
		payload := b.assertedValue(n, a, right)
		return b.emitEval(n, ir.OpEq, result, payload, bOp), nil
	})
	if err == nil && op == ir.OpNe {
		equal = b.emitEval(n, ir.OpNot, result, equal)
	}
	return equal, err
}

func (b *irBuilder) typeIs(n ast.Node, v ir.Operand, target ir.TypeID) ir.Operand {
	if b.l.types.canWiden(b.operandType(v), target) {
		return b.emitEval(n, ir.OpNe, b.l.types.boolType(), v, ir.Const{Type: b.operandType(v)})
	}
	dst := b.allocValue(b.l.types.boolType())
	b.emit(ir.Eval{Origin: b.at(n), Dst: dst, Op: ir.OpTypeIs, Type: target, Args: []ir.Operand{v}})
	return ir.Value{ID: dst}
}

func (b *irBuilder) assertedValue(n ast.Node, v ir.Operand, target ir.TypeID) ir.Operand {
	if b.l.types.canWiden(b.operandType(v), target) {
		return b.emitEval(n, ir.OpConvert, target, v)
	}
	return b.emitEval(n, ir.OpTypeAssert, target, v)
}

func (b *irBuilder) checkAssertion(n ast.Node, v ir.Operand, target ir.TypeID) error {
	source := b.operandType(v)
	sourceIface, ok := b.l.types.goType(source).Underlying().(*types.Interface)
	if ok && b.l.sel.Opaque().RejectsUnwrap(b.l.types.goType(target), sourceIface) {
		return fmt.Errorf("%s: opaque errors do not model Unwrap", b.l.pos(n))
	}
	iface := b.l.types.base(source).(ir.InterfaceType)
	if iface.Open || b.l.types.canWiden(source, target) || slices.Contains(iface.Implementors, target) {
		return nil
	}
	return fmt.Errorf("%s: assertion type %s outside implementors of %s", b.l.pos(n), b.l.types.goType(target), b.l.types.goType(source))
}

func (fb *funcBuilder) assertion(e *ast.TypeAssertExpr, comma bool) ([]ir.Operand, error) {
	v, err := fb.evalExpr(e.X)
	if err != nil {
		return nil, err
	}
	ty, err := fb.l.types.lower(fb.l.pkg.Info.TypeOf(e.Type))
	if err != nil {
		return nil, err
	}
	if err := fb.checkAssertion(e, v, ty); err != nil {
		return nil, err
	}
	ok := fb.typeIs(e, v, ty)
	if !comma {
		bad := fb.emitEval(e, ir.OpNot, fb.l.types.boolType(), ok)
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapTypeAssert, Cond: bad})
	}
	return []ir.Operand{fb.assertedValue(e, v, ty), ok}, nil
}

// dispatch builds an ordinary IR body so receiver adaptation, method contracts
// and recursion cutoffs follow the static call path.
func (l *lowerer) dispatch(c *ast.CallExpr, sel *types.Selection) (ir.Callee, error) {
	t := sel.Recv()
	if recvIface, _ := t.Underlying().(*types.Interface); l.sel.Opaque().Implements(recvIface) {
		return ir.Callee{}, fmt.Errorf("%s: opaque errors do not model %s", l.pos(c), sel.Obj().Name())
	}
	iface, err := l.types.lower(t)
	if err != nil {
		return ir.Callee{}, err
	}
	name := sel.Obj().Name()
	index := sel.Index()[len(sel.Index())-1]
	callee := ir.Callee{
		Kind:   ir.CalleeIface,
		Iface:  iface,
		Name:   l.pkg.CallName(sel.Obj().(*types.Func)),
		Method: &index,
	}
	method, err := l.types.lowerMethod(sel.Obj().(*types.Func), index, c)
	if err != nil {
		return callee, err
	}
	if l.types.base(iface).(ir.InterfaceType).Open {
		return callee, nil
	}
	key := dispatchKey{iface, index}
	if id, ok := l.dispatchIDs[key]; ok {
		callee.Func = id
		return callee, nil
	}
	b := l.newIRBuilder("$dispatch."+name, l.spanOf(c))
	param := func(ty ir.TypeID) ir.Operand {
		loc := b.addLocalDecl("", ty, nil)
		b.fn.Params = append(b.fn.Params, loc)
		return b.load(c, ty, ir.Local{Local: loc})
	}
	recv := param(iface)
	var args []ir.Operand
	for _, ty := range method.Params {
		args = append(args, param(ty))
	}
	b.fn.Results = slices.Clone(method.Results)
	world, _ := l.types.worlds.Lookup(t)
	for _, impl := range world {
		if err := l.emitDispatchBranch(&b, c, sel, name, impl, recv, args); err != nil {
			return callee, err
		}
	}
	b.emit(ir.Trap{Origin: b.at(c), Kind: ir.TrapPanic, Cond: ir.Const{Type: l.types.boolType(), Bool: true}})
	callee.Func = ir.FuncID(1 + len(l.funcIDs) + len(l.dispatchers))
	l.dispatchIDs[key] = callee.Func
	l.dispatchers = append(l.dispatchers, b.fn)
	return callee, nil
}

func (l *lowerer) emitDispatchBranch(b *irBuilder, c *ast.CallExpr, sel *types.Selection, name string, impl types.Type, recv ir.Operand, args []ir.Operand) error {
	obj, indices, _ := types.LookupFieldOrMethod(impl, false, sel.Obj().Pkg(), name)
	target := obj.(*types.Func)
	fid, ok := l.funcIDs[target.Origin()]
	if !ok {
		return fmt.Errorf("%s: missing implementation %s", l.pos(c), target.FullName())
	}
	ty, err := l.types.lower(impl)
	if err != nil {
		return err
	}
	match := b.typeIs(c, recv, ty)
	body, err := b.capture(func() error {
		value := b.emitEval(c, ir.OpTypeAssert, ty, recv)
		var place ir.Place = b.tempLocal(ty)
		b.emit(ir.Assign{Origin: b.at(c), Dst: place, Src: value})
		effective := impl
		path := indices[:len(indices)-1]
		if len(path) > 0 {
			if _, ptr := impl.(*types.Pointer); ptr {
				b.nilTrap(c, value)
				place = ir.Deref{Ptr: value}
			}
			place, effective, err = b.selectionPath(c, place, impl, path)
			if err != nil {
				return err
			}
		}
		want := target.Type().(*types.Signature).Recv().Type()
		if len(path) > 0 || !types.Identical(want, effective) {
			value, err = b.adaptReceiver(c, place, effective, want)
			if err != nil {
				return err
			}
		}
		var dsts []ir.ValueID
		var vals []ir.Operand
		for _, rty := range b.fn.Results {
			dst := b.allocValue(rty)
			dsts = append(dsts, dst)
			vals = append(vals, ir.Value{ID: dst})
		}
		b.emit(
			ir.Call{Origin: b.at(c), Callee: ir.Callee{Kind: ir.CalleeFunc, Func: fid}, Args: append([]ir.Operand{value}, args...), Dsts: dsts},
			ir.Return{Origin: b.at(c), Vals: vals},
		)
		return nil
	})
	if err != nil {
		return err
	}
	b.emitIf(c, match, body, nil)
	return nil
}

func untypedNil() ir.Const { return ir.Const{Type: -1} }
func isUntypedNil(v ir.Operand) bool {
	c, ok := v.(ir.Const)
	return ok && c.Type == untypedNil().Type
}

func (b *irBuilder) coerceAt(n ast.Node, v ir.Operand, target types.Type) (ir.Operand, error) {
	return b.coerceGo(func() ir.Origin { return b.at(n) }, v, target)
}

func (b *irBuilder) coerceGo(origin func() ir.Origin, v ir.Operand, target types.Type) (ir.Operand, error) {
	if target == nil || (!isUntypedNil(v) && !types.IsInterface(target)) {
		return v, nil
	}
	want, err := b.l.types.lower(target)
	if err != nil {
		return nil, err
	}
	if isUntypedNil(v) {
		return ir.Const{Type: want}, nil
	}
	got := b.operandType(v)
	if got == want {
		return v, nil
	}
	iface := b.l.types.base(want).(ir.InterfaceType)
	if !b.l.types.canBox(got, iface) {
		return nil, fmt.Errorf("boxed type outside configured implementors")
	}
	dst := b.allocValue(want)
	b.emit(ir.Eval{Origin: origin(), Op: ir.OpConvert, Dst: dst, Type: want, Args: []ir.Operand{v}})
	return ir.Value{ID: dst}, nil
}

func (fb *funcBuilder) lowerTypeSwitch(s *ast.TypeSwitchStmt) error {
	if err := fb.lowerStmt(s.Init); err != nil || fb.unreachable {
		return err
	}
	var guard ast.Expr
	switch a := s.Assign.(type) {
	case *ast.ExprStmt:
		guard = a.X
	case *ast.AssignStmt:
		guard = a.Rhs[0]
	}
	v, err := fb.evalExpr(guard.(*ast.TypeAssertExpr).X)
	if err != nil {
		return err
	}
	info := fb.l.pkg.Info
	end := ir.LabelID(fb.fn.Labels)
	fb.fn.Labels++
	defer fb.setBreak(breakTo{kind: breakLabel, label: end})()
	err = fb.switchCases(s.Body, func(e ast.Expr) (ir.Operand, error) {
		if info.Types[e].IsNil() {
			return fb.emitEval(e, ir.OpEq, fb.l.types.boolType(), v, ir.Const{Type: fb.operandType(v)}), nil
		}
		ty, err := fb.l.types.lower(info.TypeOf(e))
		if err != nil {
			return nil, err
		}
		if err := fb.checkAssertion(e, v, ty); err != nil {
			return nil, err
		}
		return fb.typeIs(e, v, ty), nil
	}, func(c *ast.CaseClause) error {
		if local, ok := info.Implicits[c].(*types.Var); ok {
			loc, err := fb.addLocal(local, fb.l.spanOf(c))
			if err != nil {
				return err
			}
			value := v
			if len(c.List) == 1 && !info.Types[c.List[0]].IsNil() {
				value = fb.assertedValue(c, v, fb.fn.Locals[loc].Type)
			}
			fb.emit(ir.Assign{Origin: fb.at(c), Dst: ir.Local{Local: loc}, Src: value})
		}
		return fb.lowerStmt(&ast.BlockStmt{List: c.Body})
	})
	if err == nil {
		fb.emit(ir.Label{Origin: fb.at(s), Target: end})
		if fb.jumpTargets[end] {
			fb.unreachable = false
		}
	}
	return err
}
