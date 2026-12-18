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

func configuredWorld(pkg *frontend.TypedPackage, suite *frontend.SuiteSpec) (map[types.Type][]types.Type, []*types.TypeName, error) {
	worlds := map[types.Type][]types.Type{}
	var names []*types.TypeName
	for _, key := range slices.Sorted(maps.Keys(suite.Implementors)) {
		t, _, err := pkg.ResolveType(key)
		if err != nil {
			return nil, nil, err
		}
		t = types.Unalias(t)
		iface, ok := t.Underlying().(*types.Interface)
		if !ok {
			return nil, nil, fmt.Errorf("implementors: %s is not an interface", key)
		}
		if _, exists := identicalKey(worlds, t); exists {
			return nil, nil, fmt.Errorf("duplicate implementors for %s", key)
		}
		worlds[t] = nil
		for _, text := range suite.Implementors[key] {
			impl, refs, err := pkg.ResolveType(text)
			if err != nil {
				return nil, nil, err
			}
			impl = types.Unalias(impl)
			if types.IsInterface(impl) || !types.Implements(impl, iface) {
				return nil, nil, fmt.Errorf("implementors: %s is not a concrete implementation of %s", text, key)
			}
			if slices.ContainsFunc(worlds[t], func(u types.Type) bool { return types.Identical(u, impl) }) {
				return nil, nil, fmt.Errorf("duplicate implementor %s", text)
			}
			worlds[t] = append(worlds[t], impl)
			names = append(names, refs...)
		}
	}
	return worlds, names, nil
}

type worldCache struct {
	explicit   map[types.Type][]types.Type
	candidates []types.Type
	inferred   map[types.Type]inferredWorld
}

type inferredWorld struct {
	checked int
	types   []types.Type
}

// implementors returns the candidate dynamic types of t and whether the suite listed them.
func (w *worldCache) implementors(t types.Type) ([]types.Type, bool) {
	t = types.Unalias(t)
	if key, ok := identicalKey(w.explicit, t); ok {
		return w.explicit[key], true
	}
	key, _ := identicalKey(w.inferred, t)
	entry := w.inferred[key]
	if entry.checked == len(w.candidates) {
		return entry.types, false
	}
	iface := t.Underlying().(*types.Interface)
	for _, candidate := range w.candidates[entry.checked:] {
		for _, impl := range []types.Type{candidate, types.NewPointer(candidate)} {
			if types.Implements(impl, iface) {
				entry.types = append(entry.types, impl)
			}
		}
	}
	slices.SortFunc(entry.types, func(a, b types.Type) int { return strings.Compare(a.String(), b.String()) })
	entry.checked = len(w.candidates)
	w.inferred[key] = entry
	return entry.types, false
}

func worldPolicy(world []types.Type) (open bool, exceededLimit int) {
	if len(world) > maxImplementors {
		return true, maxImplementors
	}
	return len(world) == 0, 0
}

type dispatchKey struct {
	iface  ir.TypeID
	method int
}

// Receiver identity matters for embedded methods and identical unnamed interfaces.
type methodUses map[types.Type]map[int]*ast.SelectorExpr

func (uses methodUses) sites(t types.Type) map[int]*ast.SelectorExpr {
	if key, ok := identicalKey(uses, types.Unalias(t)); ok {
		return uses[key]
	}
	return nil
}

func (uses methodUses) selectMethod(sel *types.Selection, site *ast.SelectorExpr) {
	recv := types.Unalias(sel.Recv())
	sites := uses.sites(recv)
	if sites == nil {
		sites = make(map[int]*ast.SelectorExpr)
		uses[recv] = sites
	}
	index := sel.Index()[len(sel.Index())-1]
	if prev := sites[index]; prev == nil || site.Pos() < prev.Pos() {
		sites[index] = site
	}
}

func (tt *typeTable) lowerInterface(t types.Type, iface *types.Interface) (ir.TypeID, error) {
	if other, ok := identicalKey(tt.interfaces, t); ok {
		return tt.interfaces[other], nil
	}
	id := ir.TypeID(len(tt.list))
	tt.interfaces[t] = id
	tt.goTypes[id] = t

	world, configured := tt.worlds.implementors(t)
	out := ir.InterfaceType{Inferred: !configured, MethodCount: iface.NumMethods()}
	out.Open, out.ExceededLimit = worldPolicy(world)
	if out.Inferred && iface.Empty() {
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
		sites := tt.methods.sites(t)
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
	types := &b.l.types
	for _, id := range []ir.TypeID{left, right} {
		if ptr, ok := types.base(id).(ir.PointerType); ok {
			if gt := types.goType(ptr.Elem); gt != nil && amd64Sizes.Sizeof(gt) == 0 {
				return nil, fmt.Errorf("%s: unsupported comparison of pointers to zero-size type %s", b.l.pos(n), gt)
			}
		}
	}
	leftIface, leftIsInterface := types.base(left).(ir.InterfaceType)
	rightIface, rightIsInterface := types.base(right).(ir.InterfaceType)
	switch {
	case leftIsInterface && rightIsInterface:
		return nil, fmt.Errorf("%s: comparison between two interface values is unsupported", b.l.pos(n))
	case rightIsInterface:
		a, bOp, left, right, leftIface = bOp, a, right, left, rightIface
	case !leftIsInterface:
		if st, ok := types.base(left).(ir.StructType); ok {
			return b.structEquality(n, op, result, st, a, bOp)
		}
		return b.emitEval(n, op, result, a, bOp), nil
	}

	concrete, target := types.goType(right), types.goType(left)
	if !types.canBox(right, leftIface) {
		return nil, fmt.Errorf("%s: comparison type %s outside implementors of %s", b.l.pos(n), concrete, target)
	}
	switch types.base(right).(type) {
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

// A fmt.Errorf wrapper exposes Error and one of two Unwrap signatures.
func observesUnwrap(t types.Type) bool {
	iface, ok := t.Underlying().(*types.Interface)
	if !ok {
		return false
	}
	errType := types.Universe.Lookup("error").Type()
	unwrap := false
	for method := range iface.Methods() {
		sig := method.Type().(*types.Signature)
		if sig.Params().Len() != 0 || sig.Results().Len() != 1 {
			return false
		}
		result := sig.Results().At(0).Type()
		switch method.Name() {
		case "Error":
			if !types.Identical(result, types.Typ[types.String]) {
				return false
			}
		case "Unwrap":
			unwrap = types.Identical(result, errType) || types.Identical(result, types.NewSlice(errType))
		default:
			return false
		}
	}
	return unwrap
}

func (b *irBuilder) checkAssertion(n ast.Node, v ir.Operand, target ir.TypeID) error {
	source := b.operandType(v)
	sourceIface, ok := b.l.types.goType(source).Underlying().(*types.Interface)
	if b.l.opaqueError != nil && observesUnwrap(b.l.types.goType(target)) && ok && types.Implements(b.l.opaqueError, sourceIface) {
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
	iface, err := l.types.lower(t)
	if err != nil {
		return ir.Callee{}, err
	}
	name := sel.Obj().Name()
	index := sel.Index()[len(sel.Index())-1]
	callee := ir.Callee{
		Kind:   ir.CalleeIface,
		Iface:  iface,
		Name:   callName(l.pkg, sel.Obj().(*types.Func)),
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
	world, _ := l.types.worlds.implementors(t)
	for _, impl := range world {
		obj, indices, _ := types.LookupFieldOrMethod(impl, false, sel.Obj().Pkg(), name)
		target := obj.(*types.Func)
		fid, ok := l.funcIDs[target.Origin()]
		if !ok {
			return callee, fmt.Errorf("%s: missing implementation %s", l.pos(c), target.FullName())
		}
		ty, err := l.types.lower(impl)
		if err != nil {
			return callee, err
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
			for _, ty := range b.fn.Results {
				dst := b.allocValue(ty)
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
			return callee, err
		}
		b.emitIf(c, match, body, nil)
	}
	b.emit(ir.Trap{Origin: b.at(c), Kind: ir.TrapPanic, Cond: ir.Const{Type: l.types.boolType(), Bool: true}})
	callee.Func = ir.FuncID(1 + len(l.funcIDs) + len(l.dispatchers))
	l.dispatchIDs[key] = callee.Func
	l.dispatchers = append(l.dispatchers, b.fn)
	return callee, nil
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
	}
	return err
}
