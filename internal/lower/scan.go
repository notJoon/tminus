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
	name := LocalFuncName(f)
	var pointee types.Type
	for _, p := range scanParams(f) {
		if !scanInput(p.Type(), true) {
			return nil, fmt.Errorf("%s: unsupported symbolic input %s (%s)", name, p.Name(), p.Type())
		}
		if ptr, ok := p.Type().Underlying().(*types.Pointer); ok {
			// Separate heap objects cannot represent overlapping fields or array windows.
			if pointee != nil && (!harnessScalar(ptr.Elem()) || !types.Identical(pointee, ptr.Elem())) {
				return nil, fmt.Errorf("%s: multiple symbolic pointers require the same scalar element type", name)
			}
			pointee = ptr.Elem()
		}
	}
	return lowerFunction(pkg, f, true)
}

// LowerFunction lowers a single declaration and its dependencies without constraining its input types.
func LowerFunction(pkg *frontend.TypedPackage, f *types.Func) (*ir.Program, error) {
	return lowerFunction(pkg, f, false)
}

func lowerFunction(pkg *frontend.TypedPackage, f *types.Func, scan bool) (*ir.Program, error) {
	suite := frontend.SuiteSpec{Specs: []frontend.VerificationSpec{{ID: LocalFuncName(f)}}}
	sel, err := selectRoots(pkg, &suite, f)
	if err != nil {
		return nil, err
	}
	if scan {
		sel.scanRoot = f
	}
	return LowerSelected(pkg, &frontend.SuiteSpec{}, sel)
}

func (l *lowerer) addScanHarness(f *types.Func, decl *ast.FuncDecl) error {
	name := LocalFuncName(f)
	target := l.funcIDs[f]
	fn := &l.prog.Funcs[target]
	b := funcBuilder{irBuilder: l.newIRBuilder("$scan."+name, fn.Span), locals: make(map[*types.Var]ir.LocalID), order: newEffectAnalyzer(l.pkg, decl.Body)}
	params := scanParams(f)
	var premises []ast.Expr
	for _, stmt := range decl.Body.List {
		kind, arg, err := b.harnessStatement(stmt)
		if err != nil {
			return err
		}
		if kind != "Assume" {
			break
		}
		var impure bool
		ast.Inspect(arg, func(n ast.Node) bool {
			switch e := n.(type) {
			case *ast.CallExpr:
				impure = !l.pkg.Info.Types[e.Fun].IsType()
			case *ast.UnaryExpr:
				impure = e.Op == token.AND || e.Op == token.ARROW
			}
			return !impure
		})
		if impure {
			return fmt.Errorf("%s: scan premise must read inputs without calls, address-taking or receives", l.pos(arg))
		}
		premises = append(premises, arg)
	}
	var args []ir.Operand
	used := map[string]bool{}
	for _, param := range fn.Params {
		used[fn.Locals[param].Name] = true
	}
	for i, param := range fn.Params {
		local := fn.Locals[param]
		label := local.Name
		if label == "" || label == "_" {
			label = fmt.Sprintf("arg%d", i)
			for used[label] {
				label += "_"
			}
			used[label] = true
		}
		dst := b.allocValue(local.Type)
		b.emit(ir.Choose{Origin: b.origin(local.Span), Dst: dst, Input: label})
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
	l.prog.Specs = []ir.Spec{{ID: name, Harness: ir.FuncID(len(l.prog.Funcs)), Expect: "unsat", CheckSafety: true, LoopFuel: defaultLoopFuel}}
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
