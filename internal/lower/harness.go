package lower

import (
	"fmt"
	"go/ast"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// LowerHarnesses follows the same declaration dependencies as a suite calling
// each root, then emits the selected Go bodies as the actual IR harnesses.
func LowerHarnesses(pkg *frontend.TypedPackage, decls []*ast.FuncDecl) (*ir.Program, error) {
	var suite frontend.SuiteSpec
	roots := make(map[*types.Func]bool, len(decls))
	for _, decl := range decls {
		f := pkg.Info.Defs[decl.Name].(*types.Func)
		roots[f] = true
		suite.Specs = append(suite.Specs, frontend.VerificationSpec{ID: f.Name(), Steps: []frontend.CallStep{{Call: f.Name()}}})
	}
	sel, err := Select(pkg, &suite)
	if err != nil {
		return nil, err
	}
	return lowerSelected(pkg, &suite, sel, roots)
}

func intrinsic(f *types.Func) string {
	if f != nil && f.Pkg() != nil && f.Pkg().Path() == "github.com/notJoon/tminus/tm" && f.Pkg().Scope().Lookup(f.Name()) == f {
		switch f.Name() {
		case "Assume", "Assert":
			return f.Name()
		}
	}
	return ""
}

func (fb *funcBuilder) harnessStatement(stmt ast.Stmt) (string, ast.Expr, error) {
	expr, ok := stmt.(*ast.ExprStmt)
	if !ok {
		return "", nil, nil
	}
	call, ok := expr.X.(*ast.CallExpr)
	if !ok {
		return "", nil, nil
	}
	f, _ := calleeFunc(fb.l.pkg.Info, call.Fun)
	name := intrinsic(f)
	if name == "" {
		return "", nil, nil
	}
	if len(call.Args) != 1 || !types.Identical(f.Type().(*types.Signature).Params().At(0).Type(), types.Typ[types.Bool]) {
		return "", nil, fmt.Errorf("%s: %s requires one bool argument", fb.l.pos(call), name)
	}
	return name, call.Args[0], nil
}

func harnessScalar(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
}

// A same-package predicate taking scalars by value cannot mutate its caller.
// Its body and dependencies must lower without globals or abstract calls.
func (fb *funcBuilder) premiseCall(call *ast.CallExpr) bool {
	info := fb.l.pkg.Info
	if info.Types[call.Fun].IsType() {
		return true
	}
	f, _ := calleeFunc(info, call.Fun)
	if f == nil || f.Pkg() != fb.l.pkg.Pkg {
		return false
	}
	sig := f.Type().(*types.Signature)
	if sig.Recv() != nil || sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type().Underlying(), types.Typ[types.Bool]) {
		return false
	}
	for p := range sig.Params().Variables() {
		if !harnessScalar(p.Type()) {
			return false
		}
	}
	return true
}

func (fb *funcBuilder) lowerHarness(decl *ast.FuncDecl) error {
	if len(fb.fn.Results) != 0 {
		return fmt.Errorf("%s: harness must not return values", fb.l.pos(decl))
	}
	for _, field := range decl.Type.Params.List {
		if !harnessScalar(fb.l.pkg.Info.TypeOf(field.Type)) || len(field.Names) == 0 {
			return fmt.Errorf("%s: harness inputs must be named scalar parameters", fb.l.pos(field))
		}
		for _, name := range field.Names {
			if name.Name == "_" {
				return fmt.Errorf("%s: harness input needs a name", fb.l.pos(name))
			}
			local := fb.locals[fb.l.pkg.Info.Defs[name].(*types.Var)]
			value := fb.allocValue(fb.fn.Locals[local].Type)
			fb.emit(ir.Choose{Origin: fb.at(name), Dst: value, Input: name.Name}, ir.Assign{Origin: fb.at(name), Dst: ir.Local{Local: local}, Src: ir.Value{ID: value}})
		}
	}
	fb.fn.Params = nil
	started, claimed := false, false
	for _, stmt := range decl.Body.List {
		kind, arg, err := fb.harnessStatement(stmt)
		if err != nil {
			return err
		}
		switch kind {
		case "Assume":
			if started {
				return fmt.Errorf("%s: Assume must precede the harness body", fb.l.pos(stmt))
			}
			var impure bool
			ast.Inspect(arg, func(n ast.Node) bool {
				if call, ok := n.(*ast.CallExpr); ok && !fb.premiseCall(call) {
					impure = true
				}
				return !impure
			})
			if impure {
				return fmt.Errorf("%s: premise calls require a same-package bool predicate with scalar parameters", fb.l.pos(arg))
			}
			v, err := fb.evalExpr(arg)
			if err != nil {
				return err
			}
			fb.emit(ir.Assume{Origin: fb.at(arg), Cond: v})
		case "Assert":
			started, claimed = true, true
			var locals []ir.LocalID
			ast.Inspect(arg, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					v, _ := fb.l.pkg.Info.Uses[id].(*types.Var)
					if loc, ok := fb.locals[v]; ok && !slices.Contains(locals, loc) {
						locals = append(locals, loc)
					}
				}
				return true
			})
			v, err := fb.evalExpr(arg)
			if err != nil {
				return err
			}
			fb.emit(ir.Assert{Origin: fb.at(arg), Cond: v, Locals: locals})
		default:
			if claimed {
				return fmt.Errorf("%s: only trailing Assert statements are allowed", fb.l.pos(stmt))
			}
			started = true
			switch stmt.(type) {
			case *ast.DeclStmt, *ast.AssignStmt, *ast.ExprStmt, *ast.IncDecStmt:
				if err := fb.lowerStmt(stmt); err != nil {
					return err
				}
			default:
				return fmt.Errorf("%s: harness must be straight-line", fb.l.pos(stmt))
			}
		}
	}
	if !claimed {
		return fmt.Errorf("%s: harness requires a trailing Assert", fb.l.pos(decl))
	}
	return nil
}
