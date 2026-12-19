package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"github.com/notJoon/tminus/internal/evalorder"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

type sliceParam struct {
	name string
	elem types.Type
	pos  token.Position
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
		collectSliceElems(p.Type(), p.Name(), pos, func(sp sliceParam) {
			slices = append(slices, sp)
		})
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

func collectSliceElems(t types.Type, name string, pos token.Position, fn func(sliceParam)) {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		fn(sliceParam{name: name, elem: u.Elem(), pos: pos})
	case *types.Pointer:
		collectSliceElems(u.Elem(), name, pos, fn)
	case *types.Struct:
		for f := range u.Fields() {
			collectSliceElems(f.Type(), name, pos, fn)
		}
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
	l.prog.Specs = append(l.prog.Specs, harnessSpec(name, ir.FuncID(len(l.prog.Funcs))))
	l.prog.Funcs = append(l.prog.Funcs, b.fn)
	return nil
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
