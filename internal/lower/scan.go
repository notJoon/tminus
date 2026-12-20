package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/evalorder"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

type sliceParam struct {
	name string
	elem types.Type
}

func checkInputs(fset *token.FileSet, f *types.Func, mode FuncMode) error {
	name := frontend.FuncName(f)
	var pointee types.Type
	var previous string
	var slices []sliceParam
	var ptrPos token.Position
	for _, p := range frontend.RecvAndParams(f) {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		pos := fset.PositionFor(p.Pos(), false)
		if reason := scanInput(p.Type(), true, ""); reason != "" {
			if mode == ModeScan {
				reason += "; write a VerifyXxx Go harness that constructs this value"
			}
			return fmt.Errorf("func %s: %s: unsupported symbolic input %s (%s): %s", name, pos, p.Name(), p.Type(), reason)
		}
		if ptr, ok := p.Type().Underlying().(*types.Pointer); ok {
			// Separate heap objects cannot represent overlapping fields or array windows.
			if pointee != nil && !types.Identical(pointee, ptr.Elem()) {
				return fmt.Errorf("func %s: %s: symbolic pointer inputs %s and %s must point to the same scalar type (%s points to %s, %s points to %s)", name, pos, previous, p.Name(), previous, pointee, p.Name(), ptr.Elem())
			}
			if pointee != nil && !frontend.IsScalar(ptr.Elem()) {
				return fmt.Errorf("func %s: %s: symbolic pointer inputs %s and %s point to %s, which is not a scalar type", name, pos, previous, p.Name(), pointee)
			}
			previous, pointee, ptrPos = p.Name(), ptr.Elem(), pos
		}
		for _, elem := range sliceElements(p.Type()) {
			slices = append(slices, sliceParam{p.Name(), elem})
		}
	}
	if pointee != nil {
		for _, sp := range slices {
			if typeContainsElem(pointee, sp.elem) {
				return fmt.Errorf("func %s: %s: symbolic pointer input %s (%s) may alias slice input %s ([]%s)", name, ptrPos, previous, types.NewPointer(pointee), sp.name, sp.elem)
			}
		}
	}
	return nil
}

func sliceElements(t types.Type) []types.Type {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return []types.Type{u.Elem()}
	case *types.Pointer:
		return sliceElements(u.Elem())
	case *types.Struct:
		var elems []types.Type
		for f := range u.Fields() {
			elems = append(elems, sliceElements(f.Type())...)
		}
		return elems
	default:
		return nil
	}
}

func typeContainsElem(t, elem types.Type) bool {
	if types.Identical(t.Underlying(), elem.Underlying()) {
		return true
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if typeContainsElem(f.Type(), elem) {
				return true
			}
		}
	case *types.Array:
		return typeContainsElem(u.Elem(), elem)
	}
	return false
}

// Input pointers can select whole globals and pointer values held in globals. Input
// slices can select whole arrays and live slice backings. Reject other reachable
// storage overlaps before projection erases fields or Go type distinctions.
func (l *lowerer) checkGlobalInputOverlap() error {
	for _, p := range frontend.RecvAndParams(l.root) {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		ptr, _ := p.Type().Underlying().(*types.Pointer)
		elems := sliceElements(p.Type())
		if ptr == nil && len(elems) == 0 {
			continue
		}
		for _, decl := range l.sel.Decls {
			g, ok := decl.(*types.Var)
			if !ok || g.Name() == "_" {
				continue
			}
			if unmodeledGlobalOverlap(g.Type(), ptr, elems) {
				return fmt.Errorf("func %s: %s: symbolic input %s (%s) may overlap unmodeled storage of package variable %s (%s)", frontend.FuncName(l.root), l.posOf(p.Pos()), p.Name(), p.Type(), g.Name(), g.Type())
			}
		}
	}
	return nil
}

func unmodeledGlobalOverlap(global types.Type, ptr *types.Pointer, elems []types.Type) bool {
	if ptr != nil && !types.Identical(ptr.Elem(), global) {
		stored, ok := global.Underlying().(*types.Pointer)
		if (!ok || !types.Identical(ptr.Elem(), stored.Elem())) && reachableOverlap(global, ptr.Elem()) {
			return true
		}
	}
	// Scalar arrays and slices use the executor's typed backing candidates.
	switch u := global.Underlying().(type) {
	case *types.Basic:
		if frontend.IsScalar(global) {
			return false
		}
	case *types.Array:
		if frontend.IsScalar(u.Elem()) {
			return false
		}
	case *types.Slice:
		if frontend.IsScalar(u.Elem()) {
			return false
		}
	}
	return slices.ContainsFunc(elems, func(elem types.Type) bool { return reachableOverlap(global, elem) })
}

func reachableOverlap(global, input types.Type) bool {
	seen := make(map[types.Type]bool)
	var visit func(types.Type) bool
	visit = func(t types.Type) bool {
		if seen[t] {
			return false
		}
		seen[t] = true
		if typeContainsElem(input, t) {
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return visit(u.Elem())
		case *types.Array:
			return visit(u.Elem())
		case *types.Slice:
			return visit(u.Elem())
		case *types.Struct:
			for field := range u.Fields() {
				if visit(field.Type()) {
					return true
				}
			}
		case *types.Basic:
			return u.Kind() == types.UnsafePointer
		default:
			return true // reference contents cannot be enumerated
		}
		return false
	}
	return visit(global)
}

// A scan can reuse initialized state only while no use can write or expose its storage.
func isMutableGlobal(pkg *frontend.Package, v *types.Var) bool {
	if v.Exported() {
		return true
	}
	sliceTy, slice := v.Type().Underlying().(*types.Slice)
	if slice {
		if !frontend.IsScalar(sliceTy.Elem()) {
			return true
		}
		// A read-only header can still refer to storage owned by another variable.
		for _, init := range pkg.Info.InitOrder {
			if slices.Contains(init.Lhs, v) {
				switch rhs := ast.Unparen(init.Rhs).(type) {
				case *ast.CompositeLit:
				case *ast.CallExpr:
					if frontend.BuiltinName(pkg.Info, rhs.Fun) != "make" {
						return true
					}
				default:
					return true
				}
			}
		}
	} else if !selfContained(v.Type()) {
		return true
	}
	for _, file := range pkg.Files {
		mutable := false
		ast.PreorderStack(file, nil, func(n ast.Node, parents []ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if ok && pkg.Info.Uses[id] == v {
				mutable = mutable || globalUseMayWrite(pkg.Info, id, parents, slice)
			}
			return !mutable
		})
		if mutable {
			return true
		}
	}
	return false
}

func selfContained(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Array:
		return selfContained(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if !selfContained(f.Type()) {
				return false
			}
		}
		return true
	default:
		return frontend.IsScalar(t)
	}
}

func globalUseMayWrite(info *types.Info, use ast.Node, parents []ast.Node, sharesBacking bool) bool {
	for i := len(parents) - 1; i >= 0; i-- {
		parent := parents[i]
		switch x := parent.(type) {
		case *ast.ParenExpr:
		case *ast.SelectorExpr:
			if addr, _ := frontend.RecvMode(info, x); addr {
				return true
			}
		case *ast.IndexExpr:
			if x.X != use {
				return sharesBacking
			}
			sharesBacking = false // indexing reads a scalar slice element
		case *ast.SliceExpr:
			return x.X == use || sharesBacking
		case *ast.UnaryExpr:
			return x.Op == token.AND || sharesBacking
		case *ast.AssignStmt:
			return sharesBacking || slices.ContainsFunc(x.Lhs, func(lhs ast.Expr) bool { return lhs == use })
		case *ast.IncDecStmt:
			return true
		case *ast.RangeStmt:
			return use == x.Key || use == x.Value || sharesBacking
		case *ast.CallExpr:
			name := frontend.BuiltinName(info, x.Fun)
			return sharesBacking && name != "len" && name != "cap"
		default:
			return sharesBacking
		}
		use = parent
	}
	return sharesBacking
}

func (l *lowerer) addScanHarness(f *types.Func, decl *ast.FuncDecl) error {
	name := frontend.FuncName(f)
	target := l.funcIDs[f]
	fn := &l.prog.Funcs[target]
	b := funcBuilder{irBuilder: l.newIRBuilder("$scan."+name, fn.Span), locals: make(map[*types.Var]ir.LocalID), order: evalorder.New(l.pkg, &l.types.worlds, decl.Body)}
	params := frontend.RecvAndParams(f)
	var premises []ast.Expr
	for _, stmt := range decl.Body.List {
		kind, arg, err := b.harnessStatement(stmt)
		if err != nil {
			return err
		}
		if kind != intrinsicAssume {
			break
		}
		var impure bool
		ast.Inspect(arg, func(n ast.Node) bool {
			switch e := n.(type) {
			case *ast.CallExpr:
				if !l.pkg.Info.Types[e.Fun].IsType() {
					impure = true
				}
			case *ast.UnaryExpr:
				if e.Op == token.AND || e.Op == token.ARROW {
					impure = true
				}
			}
			return !impure
		})
		if impure {
			return fmt.Errorf("%s: scan premise must read inputs without calls, address-taking or receives", l.pos(arg))
		}
		premises = append(premises, arg)
	}
	var args []ir.Operand
	for i, param := range fn.Params {
		local := fn.Locals[param]
		if local.Name == "" || local.Name == "_" {
			// The body cannot observe this argument, so its zero value suffices.
			args = append(args, b.load(decl, local.Type, b.tempLocal(local.Type)))
			continue
		}
		dst := b.allocValue(local.Type)
		b.emit(ir.Choose{Origin: b.origin(local.Span), Dst: dst, Input: local.Name})
		args = append(args, ir.Value{ID: dst})
		if len(premises) > 0 {
			id, err := b.addLocal(params[i], local.Span)
			if err != nil {
				return err
			}
			b.emit(ir.Assign{Origin: b.origin(local.Span), Dst: ir.Local{Local: id}, Src: ir.Value{ID: dst}})
		}
	}
	for _, arg := range premises {
		cond, err := b.evalExpr(arg)
		if err != nil {
			return err
		}
		b.emit(ir.Assume{Origin: b.at(arg), Cond: cond})
	}
	var dsts []ir.ValueID
	for _, ty := range fn.Results {
		dsts = append(dsts, b.allocValue(ty))
	}
	b.emit(ir.Call{Origin: b.origin(fn.Span), Callee: ir.Callee{Kind: ir.CalleeFunc, Func: target}, Args: args, Dsts: dsts})
	spec := harnessSpec(name, ir.FuncID(len(l.prog.Funcs)))
	if recv := f.Type().(*types.Signature).Recv(); recv != nil && recv.Name() != "" && recv.Name() != "_" {
		t := recv.Type()
		if p, ok := t.Underlying().(*types.Pointer); ok {
			t = p.Elem()
		}
		spec.ReceiverHasUnexportedFields = hasUnexportedField(t)
	}
	l.prog.Specs = append(l.prog.Specs, spec)
	l.prog.Funcs = append(l.prog.Funcs, b.fn)
	return nil
}

// Follow value fields before projection can erase their source visibility.
func hasUnexportedField(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() != "_" && (!f.Exported() || hasUnexportedField(f.Type())) {
				return true
			}
		}
	case *types.Array:
		return hasUnexportedField(u.Elem())
	}
	return false
}

func scanInput(t types.Type, pointer bool, path string) string {
	var reason string
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			field := f.Name()
			if path != "" {
				field = path + "." + field
			}
			if reason := scanInput(f.Type(), false, field); reason != "" {
				return reason
			}
		}
		return ""
	case *types.Pointer:
		if pointer {
			return scanInput(u.Elem(), false, path)
		}
		reason = "only top-level pointer inputs are supported"
	case *types.Array:
		if frontend.IsScalar(u.Elem()) {
			return ""
		}
		reason = "arrays of non-scalar elements are not inputs"
	case *types.Slice:
		if frontend.IsScalar(u.Elem()) {
			return ""
		}
		reason = "slices of non-scalar elements are not inputs"
	default:
		if frontend.IsScalar(t) {
			return ""
		}
		reason = "expected a scalar, scalar array or supported struct"
	}
	if path != "" {
		return fmt.Sprintf("field %s has unsupported type %s (%s)", path, t, reason)
	}
	return reason
}
