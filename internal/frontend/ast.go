package frontend

import (
	"go/ast"
	"go/types"
)

// RecvMode reports whether a method call on sel takes the address of its
// receiver (pointer method on a value) or dereferences it (value method on a pointer).
func RecvMode(info *types.Info, sel *ast.SelectorExpr) (addr, deref bool) {
	s := info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal {
		return false, false
	}
	_, want := s.Obj().Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer)
	base := s.Recv()
	for _, i := range s.Index()[:len(s.Index())-1] {
		if ptr, ok := base.Underlying().(*types.Pointer); ok {
			base = ptr.Elem()
		}
		base = base.Underlying().(*types.Struct).Field(i).Type()
	}
	_, got := base.Underlying().(*types.Pointer)
	return want && !got, got && !want
}

// BuiltinName returns the Go builtin name if fun refers to a predeclared builtin.
func BuiltinName(info *types.Info, fun ast.Expr) string {
	id, ok := ast.Unparen(fun).(*ast.Ident)
	if !ok {
		return ""
	}
	b, ok := info.Uses[id].(*types.Builtin)
	if !ok {
		return ""
	}
	return b.Name()
}

// CalleeFunc resolves a static function or method expression, unwrapping generic instantiation indices.
func CalleeFunc(info *types.Info, fun ast.Expr) (*types.Func, *ast.SelectorExpr) {
	switch x := ast.Unparen(fun).(type) {
	case *ast.IndexExpr:
		return CalleeFunc(info, x.X)
	case *ast.IndexListExpr:
		return CalleeFunc(info, x.X)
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
