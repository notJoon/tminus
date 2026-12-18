package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// LowerHarness lowers one Go harness and its dependencies.
func LowerHarness(pkg *frontend.TypedPackage, decl *ast.FuncDecl) (*ir.Program, error) {
	f := pkg.Info.Defs[decl.Name].(*types.Func)
	if err := checkInputs(pkg.Fset, f); err != nil {
		return nil, err
	}
	return lowerRoot(pkg, f, rootHarness)
}

type intrinsicKind uint8

const (
	intrinsicNone intrinsicKind = iota
	intrinsicAssume
	intrinsicAssert
	intrinsicExpect
	intrinsicLoopFuel
)

func (k intrinsicKind) String() string {
	switch k {
	case intrinsicAssume:
		return "Assume"
	case intrinsicAssert:
		return "Assert"
	case intrinsicExpect:
		return "Expect"
	case intrinsicLoopFuel:
		return "LoopFuel"
	default:
		return ""
	}
}

func (k intrinsicKind) argType() *types.Basic {
	switch k {
	case intrinsicLoopFuel:
		return types.Typ[types.Int]
	case intrinsicExpect:
		return types.Typ[types.String]
	default:
		return types.Typ[types.Bool]
	}
}

func intrinsic(f *types.Func) intrinsicKind {
	if f != nil && f.Pkg() != nil && f.Pkg().Path() == "github.com/notJoon/tminus/tm" && f.Pkg().Scope().Lookup(f.Name()) == f {
		switch f.Name() {
		case "Assume":
			return intrinsicAssume
		case "Assert":
			return intrinsicAssert
		case "Expect":
			return intrinsicExpect
		case "LoopFuel":
			return intrinsicLoopFuel
		}
	}
	return intrinsicNone
}

func (fb *funcBuilder) harnessStatement(stmt ast.Stmt) (intrinsicKind, ast.Expr, error) {
	expr, ok := stmt.(*ast.ExprStmt)
	if !ok {
		return intrinsicNone, nil, nil
	}
	call, ok := expr.X.(*ast.CallExpr)
	if !ok {
		return intrinsicNone, nil, nil
	}
	f, _ := calleeFunc(fb.l.pkg.Info, call.Fun)
	kind := intrinsic(f)
	if kind == intrinsicNone {
		return intrinsicNone, nil, nil
	}
	want := kind.argType()
	params := f.Type().(*types.Signature).Params()
	if len(call.Args) != 1 || params.Len() != 1 || !types.Identical(params.At(0).Type(), want) {
		return intrinsicNone, nil, fmt.Errorf("%s: %s requires one %s argument", fb.l.pos(call), kind, want)
	}
	return kind, call.Args[0], nil
}

func harnessScalar(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
}

// Passing scalars by value keeps premise calls from mutating caller state.
// Its body and dependencies must lower without globals or abstract calls.
func (fb *funcBuilder) premiseCall(call *ast.CallExpr) bool {
	info := fb.l.pkg.Info
	switch builtinName(info, call.Fun) {
	case "len", "min", "max":
		return true
	}
	if info.Types[call.Fun].IsType() {
		return true
	}
	f, _ := fb.callee(call)
	if f == nil || !fb.l.pkg.Sources[f.Pkg()] {
		return false
	}
	sig := f.Type().(*types.Signature)
	if recv := sig.Recv(); recv != nil && !harnessScalar(recv.Type()) {
		return false
	}
	if sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type().Underlying(), types.Typ[types.Bool]) {
		return false
	}
	for p := range sig.Params().Variables() {
		if !harnessScalar(p.Type()) {
			return false
		}
	}
	return true
}

func (fb *funcBuilder) lowerHarness(decl *ast.FuncDecl, spec *ir.Spec) error {
	if len(fb.fn.Results) != 0 {
		return fmt.Errorf("%s: harness must not return values", fb.l.pos(decl))
	}
	for _, field := range decl.Type.Params.List {
		if len(field.Names) == 0 {
			return fmt.Errorf("%s: harness inputs must be named parameters", fb.l.pos(field))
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
	fb.harness = true
	started := false
	fuelPosition := 0
	for i, stmt := range decl.Body.List {
		kind, arg, err := fb.harnessStatement(stmt)
		if err != nil {
			return err
		}
		switch kind {
		case intrinsicLoopFuel:
			value := fb.l.pkg.Info.Types[arg].Value
			if i != fuelPosition || value == nil {
				return fmt.Errorf("%s: LoopFuel requires one leading constant", fb.l.pos(stmt))
			}
			n, ok := constant.Uint64Val(value)
			if !ok || n > 1<<32-1 {
				return fmt.Errorf("%s: invalid LoopFuel", fb.l.pos(stmt))
			}
			spec.LoopFuel = int(n)
		case intrinsicExpect:
			if i != 0 {
				return fmt.Errorf("%s: Expect must be the first harness statement", fb.l.pos(stmt))
			}
			value := fb.l.pkg.Info.Types[arg].Value
			if value == nil || value.Kind() != constant.String {
				return fmt.Errorf("%s: Expect requires a constant string", fb.l.pos(arg))
			}
			fuelPosition = 1
			spec.Expect = constant.StringVal(value)
			if spec.Expect != "sat" && spec.Expect != "unsat" && spec.Expect != "vacuous" {
				return fmt.Errorf("%s: Expect requires \"sat\" or \"unsat\" or \"vacuous\", got %q", fb.l.pos(arg), spec.Expect)
			}
		case intrinsicAssume:
			if started {
				return fmt.Errorf("%s: Assume must precede the harness body", fb.l.pos(stmt))
			}
			if !fb.premiseSafe(arg) {
				return fmt.Errorf("%s: premise calls require a source-backed bool predicate with scalar parameters", fb.l.pos(arg))
			}
			v, err := fb.evalExpr(arg)
			if err != nil {
				return err
			}
			fb.emit(ir.Assume{Origin: fb.at(arg), Cond: v})
		default:
			if !started {
				switch s := stmt.(type) {
				case *ast.AssignStmt:
					started = s.Tok != token.DEFINE || !fb.premiseSafe(s)
				case *ast.DeclStmt:
					started = !fb.premiseSafe(s)
				default:
					started = true
				}
			}
			if err := fb.lowerStmt(stmt); err != nil {
				return err
			}
		}
	}
	if !fb.claimed {
		return fmt.Errorf("%s: harness requires an Assert", fb.l.pos(decl))
	}
	fb.emitDefers(decl.Body)
	return nil
}

func (fb *funcBuilder) premiseSafe(node ast.Node) bool {
	var impure bool
	ast.Inspect(node, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok && !fb.premiseCall(call) {
			impure = true
		}
		return !impure
	})
	return !impure
}

func (fb *funcBuilder) lowerAssert(stmt ast.Stmt, arg ast.Expr) error {
	fb.claimed = true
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
	return nil
}
