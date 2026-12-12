package lower

import (
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

const maxImplementors = 8

func configuredWorld(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (map[string][]types.Type, []*types.TypeName, error) {
	worlds := map[string][]types.Type{}
	var names []*types.TypeName
	for _, key := range slices.Sorted(maps.Keys(suite.Implementors)) {
		t, _, err := declType(pkg, key)
		if err != nil {
			return nil, nil, err
		}
		iface, ok := t.Underlying().(*types.Interface)
		if !ok {
			return nil, nil, fmt.Errorf("implementors: %s is not an interface", key)
		}
		id := types.Unalias(t).String()
		if _, exists := worlds[id]; exists {
			return nil, nil, fmt.Errorf("duplicate implementors for %s", key)
		}
		worlds[id] = nil
		for _, text := range suite.Implementors[key] {
			impl, refs, err := declType(pkg, text)
			if err != nil {
				return nil, nil, err
			}
			impl = types.Unalias(impl)
			if types.IsInterface(impl) || !types.Implements(impl, iface) {
				return nil, nil, fmt.Errorf("implementors: %s is not a concrete implementation of %s", text, key)
			}
			if slices.ContainsFunc(worlds[id], func(t types.Type) bool { return types.Identical(t, impl) }) {
				return nil, nil, fmt.Errorf("duplicate implementor %s", text)
			}
			worlds[id] = append(worlds[id], impl)
			names = append(names, refs...)
		}
	}
	return worlds, names, nil
}

func implementors(t types.Type, explicit map[string][]types.Type, selected map[types.Object]bool) []types.Type {
	if world, ok := explicit[types.Unalias(t).String()]; ok {
		return world
	}
	iface := t.Underlying().(*types.Interface)
	var world []types.Type
	for obj := range selected {
		n, ok := obj.(*types.TypeName)
		if !ok || n.IsAlias() || types.IsInterface(n.Type()) {
			continue
		}
		for _, candidate := range []types.Type{n.Type(), types.NewPointer(n.Type())} {
			if types.Implements(candidate, iface) {
				world = append(world, candidate)
			}
		}
	}
	slices.SortFunc(world, func(a, b types.Type) int { return strings.Compare(a.String(), b.String()) })
	return world
}

func (l *lowerer) lowerInterface(t types.Type, iface *types.Interface) (ir.TypeID, error) {
	if id, ok := l.interfaces[t]; ok {
		return id, nil
	}
	for other, id := range l.interfaces {
		if types.Identical(other, t) {
			return id, nil
		}
	}
	id := ir.TypeID(len(l.prog.Types))
	l.interfaces[t] = id
	l.prog.Types = append(l.prog.Types, nil)
	var out ir.InterfaceType
	for m := range iface.Methods() {
		out.Methods = append(out.Methods, ir.IfaceMethod{Name: m.Name(), SignatureOmitted: true})
	}
	world := implementors(t, l.explicit, l.selected)
	if _, configured := l.explicit[types.Unalias(t).String()]; !configured && iface.Empty() {
		for b := range l.basics {
			world = append(world, b)
		}
		slices.SortFunc(world, func(a, b types.Type) int { return strings.Compare(a.String(), b.String()) })
	}
	if len(world) <= maxImplementors {
		for _, impl := range world {
			ty, err := l.lowerType(impl)
			if err != nil {
				return 0, err
			}
			out.Implementors = append(out.Implementors, ty)
		}
	}
	l.prog.Types[id] = out
	return id, nil
}

func (fb *funcBuilder) equality(n ast.Node, op ir.Op, result ir.TypeID, a, b ir.Operand) (ir.Operand, error) {
	left, right := fb.operandType(a), fb.operandType(b)
	if left < 0 {
		return fb.emitEval(n, op, result, ir.Const{Type: right}, b), nil
	}
	if right < 0 {
		return fb.emitEval(n, op, result, a, ir.Const{Type: left}), nil
	}
	leftIface, leftIsInterface := fb.l.baseType(left).(ir.InterfaceType)
	rightIface, rightIsInterface := fb.l.baseType(right).(ir.InterfaceType)
	switch {
	case leftIsInterface && rightIsInterface:
		return nil, fmt.Errorf("%s: comparison between two interface values is unsupported", fb.l.pos(n))
	case rightIsInterface:
		a, b, left, right, leftIface = b, a, right, left, rightIface
	case !leftIsInterface:
		return fb.emitEval(n, op, result, a, b), nil
	}

	concrete, target := fb.l.goTypes[right], fb.l.goTypes[left]
	world, configured := fb.l.explicit[target.String()]
	if !fb.canBox(right, leftIface) || configured && !slices.ContainsFunc(world, func(t types.Type) bool { return types.Identical(t, concrete) }) {
		return nil, fmt.Errorf("%s: comparison type %s outside implementors of %s", fb.l.pos(n), concrete, target)
	}
	switch fb.l.baseType(right).(type) {
	case ir.IntType, ir.BoolType, ir.StringType, ir.PointerType:
	default:
		return nil, fmt.Errorf("%s: unsupported interface payload comparison for %s", fb.l.pos(n), concrete)
	}
	match := fb.typeIs(n, a, right)
	equal, err := fb.shortCircuit(n, match, false, func() (ir.Operand, error) {
		payload := fb.assertedValue(n, a, right)
		return fb.emitEval(n, ir.OpEq, result, payload, b), nil
	})
	if err == nil && op == ir.OpNe {
		equal = fb.emitEval(n, ir.OpNot, result, equal)
	}
	return equal, err
}

func (fb *funcBuilder) typeIs(n ast.Node, v ir.Operand, target ir.TypeID) ir.Operand {
	if fb.interfaceWidening(v, target) {
		return fb.emitEval(n, ir.OpNe, fb.l.intern(ir.BoolType{}), v, ir.Const{Type: fb.operandType(v)})
	}
	dst := fb.allocValue(fb.l.intern(ir.BoolType{}))
	fb.emit(ir.Eval{Origin: fb.at(n), Dst: dst, Op: ir.OpTypeIs, Type: target, Args: []ir.Operand{v}})
	return ir.Value{ID: dst}
}

func (fb *funcBuilder) interfaceWidening(v ir.Operand, target ir.TypeID) bool {
	iface, ok := fb.l.baseType(target).(ir.InterfaceType)
	if !ok {
		return false
	}
	source := fb.operandType(v)
	return fb.canBox(source, iface) && types.AssignableTo(fb.l.goTypes[source], fb.l.goTypes[target])
}

func (fb *funcBuilder) assertedValue(n ast.Node, v ir.Operand, target ir.TypeID) ir.Operand {
	if fb.interfaceWidening(v, target) {
		return fb.emitEval(n, ir.OpConvert, target, v)
	}
	return fb.emitEval(n, ir.OpTypeAssert, target, v)
}

func (fb *funcBuilder) assertion(e *ast.TypeAssertExpr, comma bool) ([]ir.Operand, error) {
	v, err := fb.evalExpr(e.X)
	if err != nil {
		return nil, err
	}
	ty, err := fb.l.lowerType(fb.l.pkg.Info.TypeOf(e.Type))
	if err != nil {
		return nil, err
	}
	ok := fb.typeIs(e, v, ty)
	if !comma {
		bad := fb.emitEval(e, ir.OpNot, fb.l.intern(ir.BoolType{}), ok)
		fb.emit(ir.Trap{Origin: fb.at(e), Kind: ir.TrapTypeAssert, Cond: bad})
	}
	value := fb.assertedValue(e, v, ty)
	return []ir.Operand{value, ok}, nil
}

// dispatch builds an ordinary IR body so receiver adaptation, method contracts
// and recursion cutoffs follow the static call path.
func (fb *funcBuilder) dispatch(c *ast.CallExpr, sel *types.Selection) (ir.Callee, error) {
	l := fb.l
	t := sel.Recv()
	iface, err := l.lowerType(t)
	if err != nil {
		return ir.Callee{}, err
	}
	name := sel.Obj().Name()
	callee := ir.Callee{Kind: ir.CalleeIface, Iface: iface, Name: types.TypeString(t, func(*types.Package) string { return "" }) + "." + name}
	methods := l.baseType(iface).(ir.InterfaceType).Methods
	method := &methods[sel.Index()[len(sel.Index())-1]]
	if method.SignatureOmitted {
		sig := sel.Obj().Type().(*types.Signature)
		for _, part := range []struct {
			tuple *types.Tuple
			ids   *[]ir.TypeID
		}{{sig.Params(), &method.Params}, {sig.Results(), &method.Results}} {
			for v := range part.tuple.Variables() {
				ty, err := l.lowerType(v.Type())
				if err != nil {
					return callee, fmt.Errorf("%s: method %s: %w", l.pos(c), name, err)
				}
				*part.ids = append(*part.ids, ty)
			}
		}
		method.SignatureOmitted = false
	}
	world := implementors(t, l.explicit, l.selected)
	if len(world) == 0 || len(world) > maxImplementors {
		return callee, nil
	}
	b := l.newFuncBuilder("$dispatch."+name, l.spanOf(c))
	param := func(ty ir.TypeID) ir.Operand {
		loc := b.addSpecLocal("", ty)
		b.fn.Params = append(b.fn.Params, loc)
		return b.load(c, ty, ir.Local{Local: loc})
	}
	recv := param(iface)
	var args []ir.Operand
	for _, ty := range method.Params {
		args = append(args, param(ty))
	}
	b.fn.Results = slices.Clone(method.Results)
	for _, impl := range world {
		selection := types.NewMethodSet(impl).Lookup(l.pkg.Pkg, name)
		target := selection.Obj().(*types.Func)
		fid, ok := l.funcIDs[target.Origin()]
		if !ok {
			return callee, fmt.Errorf("%s: missing implementation %s", l.pos(c), target.FullName())
		}
		ty, err := l.lowerType(impl)
		if err != nil {
			return callee, err
		}
		match := b.typeIs(c, recv, ty)
		body, err := b.capture(func() error {
			value := b.emitEval(c, ir.OpTypeAssert, ty, recv)
			var place ir.Place = ir.Local{Local: b.addSpecLocal("", ty)}
			b.emit(ir.Assign{Origin: b.at(c), Dst: place, Src: value})
			effective := impl
			path := selection.Index()[:len(selection.Index())-1]
			if len(path) > 0 {
				if _, ptr := impl.(*types.Pointer); ptr {
					b.nilTrap(c, value)
					place = ir.Deref{Ptr: value}
				}
				var err error
				place, effective, err = b.selectionPath(c, place, impl, path)
				if err != nil {
					return err
				}
				b.placeTraps(c, loweredPlace{Place: place})
				ty, err = l.lowerType(effective)
				if err != nil {
					return err
				}
				value = b.load(c, ty, place)
			}
			want := target.Type().(*types.Signature).Recv().Type()
			if !types.Identical(want, effective) {
				ty, err := l.lowerType(want)
				if err != nil {
					return err
				}
				if _, ptr := want.(*types.Pointer); ptr {
					dst := b.allocValue(ty)
					b.emit(ir.AddrOf{Origin: b.at(c), Dst: dst, Src: place})
					value = ir.Value{ID: dst}
				} else {
					b.nilTrap(c, value)
					value = b.load(c, ty, ir.Deref{Ptr: value})
				}
			}
			var dsts []ir.ValueID
			var vals []ir.Operand
			for _, ty := range b.fn.Results {
				dst := b.allocValue(ty)
				dsts = append(dsts, dst)
				vals = append(vals, ir.Value{ID: dst})
			}
			b.emit(ir.Call{Origin: b.at(c), Callee: ir.Callee{Kind: ir.CalleeFunc, Func: fid}, Args: append([]ir.Operand{value}, args...), Dsts: dsts}, ir.Return{Origin: b.at(c), Vals: vals})
			return nil
		})
		if err != nil {
			return callee, err
		}
		b.emitIf(c, match, body, nil)
	}
	b.emit(ir.Trap{Origin: b.at(c), Kind: ir.TrapPanic, Cond: ir.Const{Type: l.intern(ir.BoolType{}), Bool: true}})
	callee.Func = ir.FuncID(1 + len(l.funcIDs) + len(l.dispatchers))
	l.dispatchers = append(l.dispatchers, b.fn)
	return callee, nil
}

func (fb *funcBuilder) coerce(n ast.Node, v ir.Operand, want ir.TypeID) (ir.Operand, error) {
	got := fb.operandType(v)
	if got < 0 {
		return ir.Const{Type: want}, nil
	}
	if got == want {
		return v, nil
	}
	iface, ok := fb.l.baseType(want).(ir.InterfaceType)
	if !ok {
		return v, nil
	}
	if !fb.canBox(got, iface) {
		return nil, fmt.Errorf("%s: boxed type outside configured implementors", fb.l.pos(n))
	}
	return fb.emitEval(n, ir.OpConvert, want, v), nil
}

func (fb *funcBuilder) canBox(got ir.TypeID, iface ir.InterfaceType) bool {
	if len(iface.Implementors) == 0 {
		return true
	}
	candidates := []ir.TypeID{got}
	if source, ok := fb.l.baseType(got).(ir.InterfaceType); ok {
		candidates = source.Implementors
	}
	return len(candidates) > 0 && !slices.ContainsFunc(candidates, func(t ir.TypeID) bool { return !slices.Contains(iface.Implementors, t) })
}

func (fb *funcBuilder) lowerTypeSwitch(s *ast.TypeSwitchStmt) error {
	if err := fb.lowerStmt(s.Init); err != nil {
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
	saved := fb.switchBreak
	end := ir.LabelID(fb.fn.Labels)
	fb.fn.Labels++
	fb.switchBreak = &end
	defer func() { fb.switchBreak = saved }()
	err = fb.switchCases(s.Body, func(e ast.Expr) (ir.Operand, error) {
		if info.Types[e].IsNil() {
			return fb.emitEval(e, ir.OpEq, fb.l.intern(ir.BoolType{}), v, ir.Const{Type: fb.operandType(v)}), nil
		}
		ty, err := fb.l.lowerType(info.TypeOf(e))
		if err != nil {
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
	}
	return err
}
