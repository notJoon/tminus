package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// LowerScan selects one function independently so an unsupported sibling cannot
// hide its result or extend its interface candidate set.
func LowerScan(pkg *frontend.TypedPackage, f *types.Func) (*ir.Program, error) {
	if err := checkInputs(pkg.Fset, f); err != nil {
		return nil, err
	}
	return lowerRoot(pkg, f, rootScan)
}

func checkInputs(fset *token.FileSet, f *types.Func) error {
	name := LocalFuncName(f)
	var pointee types.Type
	for _, p := range scanParams(f) {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		pos := fset.PositionFor(p.Pos(), false)
		if !scanInput(p.Type(), true) {
			return fmt.Errorf("%s: %s: unsupported symbolic input %s (%s)", pos, name, p.Name(), p.Type())
		}
		if ptr, ok := p.Type().Underlying().(*types.Pointer); ok {
			// Separate heap objects cannot represent overlapping fields or array windows.
			if pointee != nil && (!harnessScalar(ptr.Elem()) || !types.Identical(pointee, ptr.Elem())) {
				return fmt.Errorf("%s: %s: multiple symbolic pointers require the same scalar element type", pos, name)
			}
			pointee = ptr.Elem()
		}
	}
	return nil
}

// LowerFunction lowers a single declaration and its dependencies without constraining its input types.
func LowerFunction(pkg *frontend.TypedPackage, f *types.Func) (*ir.Program, error) {
	return lowerRoot(pkg, f, rootNone)
}

// LowerHarnessCallee checks a production declaration under Go harness call rules.
func LowerHarnessCallee(pkg *frontend.TypedPackage, f *types.Func) (*ir.Program, error) {
	return lowerRoot(pkg, f, rootHarnessCallee)
}

func (l *lowerer) addScanHarness(f *types.Func, decl *ast.FuncDecl) error {
	name := LocalFuncName(f)
	target := l.funcIDs[f]
	fn := &l.prog.Funcs[target]
	b := funcBuilder{irBuilder: l.newIRBuilder("$scan."+name, fn.Span), locals: make(map[*types.Var]ir.LocalID), order: newEffectAnalyzer(l.pkg, &l.sel.worlds, decl.Body)}
	params := scanParams(f)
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

func scanParams(f *types.Func) []*types.Var {
	sig := f.Type().(*types.Signature)
	params := []*types.Var{}
	if r := sig.Recv(); r != nil {
		params = append(params, r)
	}
	for v := range sig.Params().Variables() {
		params = append(params, v)
	}
	return params
}

func scanInput(t types.Type, pointer bool) bool {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if !scanInput(f.Type(), false) {
				return false
			}
		}
		return true
	case *types.Pointer:
		return pointer && scanInput(u.Elem(), false)
	case *types.Array:
		return harnessScalar(u.Elem())
	default:
		return harnessScalar(t)
	}
}
