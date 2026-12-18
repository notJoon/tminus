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
		base = FieldStruct(base).Field(i).Type()
	}
	_, got := base.Underlying().(*types.Pointer)
	return want && !got, got && !want
}

// FieldStruct unwraps a pointer if present and returns the underlying struct type, or nil.
func FieldStruct(t types.Type) *types.Struct {
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		t = ptr.Elem()
	}
	st, _ := t.Underlying().(*types.Struct)
	return st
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

// IdenticalKey looks up target in m using types.Identical equality.
func IdenticalKey[T interface {
	comparable
	types.Type
}, V any](m map[T]V, target T) (T, bool) {
	if _, ok := m[target]; ok {
		return target, true
	}
	for k := range m {
		if types.Identical(k, target) {
			return k, true
		}
	}
	return target, false
}

// IsScalar reports whether t's underlying type is an integer, boolean, or string.
func IsScalar(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0
}

// IsString reports whether t's underlying type is a Go string.
func IsString(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// RecvAndParams returns the receiver (if any) followed by all parameters of f.
func RecvAndParams(f *types.Func) []*types.Var {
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

// CallName returns the local name for package-local functions or the full qualified name for imports.
func (pkg *Package) CallName(f *types.Func) string {
	if f.Pkg() != nil && f.Pkg() != pkg.Pkg {
		return f.FullName()
	}
	return FuncName(f)
}
