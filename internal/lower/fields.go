package lower

import (
	"go/ast"
	"go/parser"
	"go/types"
)

// Keep field indexes in Go source order, including fields reached through promotion.
type fieldUses map[*types.Struct]map[int]bool

func (u fieldUses) mark(t types.Type, path []int) types.Type {
	for _, i := range path {
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			t = ptr.Elem()
		}
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			return nil
		}
		if u[st] == nil {
			u[st] = map[int]bool{}
		}
		u[st][i] = true
		t = st.Field(i).Type()
	}
	return t
}

// Raw whole-struct observations expose all leaves in declaration order.
func (u fieldUses) whole(t types.Type) {
	if st, ok := t.Underlying().(*types.Struct); ok {
		for i := range st.NumFields() {
			u.whole(u.mark(st, []int{i}))
		}
	}
}

func (u fieldUses) used(st *types.Struct, i int) bool {
	for other, fields := range u {
		if fields[i] && types.Identical(st, other) {
			return true
		}
	}
	return false
}

func (u fieldUses) specPath(decls map[string]types.Type, path string) {
	e, err := parser.ParseExpr(path)
	if err != nil {
		return
	}
	var resolve func(ast.Expr) types.Type
	resolve = func(e ast.Expr) types.Type {
		switch n := e.(type) {
		case *ast.Ident:
			return decls[n.Name]
		case *ast.IndexExpr:
			if t := resolve(n.X); t != nil {
				if a, ok := t.Underlying().(*types.Array); ok {
					return a.Elem()
				}
			}
		case *ast.SelectorExpr:
			t := resolve(n.X)
			if t == nil {
				return nil
			}
			if ptr, ok := t.Underlying().(*types.Pointer); ok {
				t = ptr.Elem()
			}
			if st, ok := t.Underlying().(*types.Struct); ok {
				for i := range st.NumFields() {
					if st.Field(i).Name() == n.Sel.Name {
						return u.mark(t, []int{i})
					}
				}
			}
		}
		return nil
	}
	resolve(e)
}
