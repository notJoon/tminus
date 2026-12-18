package call_closure

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"math/big"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// ResolvedPath is a parsed and type-checked field/index chain rooted at a spec declaration.
type ResolvedPath struct {
	Root     string
	RootType types.Type
	Steps    []PathStep
}

// PathStep is one struct field selection or constant array index along a ResolvedPath.
type PathStep struct {
	Field bool
	Index int64
}

// ResolvePath parses and validates a spec observe/set_field path against decls,
// marking any accessed struct fields in fields.
func ResolvePath(pkg *frontend.TypedPackage, decls map[string]types.Type, fields FieldUses, path string) (ResolvedPath, error) {
	var p ResolvedPath
	expr, err := parser.ParseExpr(path)
	if err != nil {
		return p, err
	}
	if _, ok := expr.(*ast.Ident); ok {
		return p, fmt.Errorf("expected field or index in %q", path)
	}
	var resolve func(ast.Expr) (types.Type, error)
	resolve = func(expr ast.Expr) (types.Type, error) {
		switch n := expr.(type) {
		case *ast.Ident:
			t := decls[n.Name]
			if t == nil {
				return nil, fmt.Errorf("unknown decl %q", n.Name)
			}
			p.Root, p.RootType = n.Name, t
			return t, nil
		case *ast.SelectorExpr:
			t, err := resolve(n.X)
			if err != nil {
				return nil, err
			}
			if st := FieldStruct(t); st != nil {
				for i := range st.NumFields() {
					if st.Field(i).Name() == n.Sel.Name {
						p.Steps = append(p.Steps, PathStep{Field: true, Index: int64(i)})
						return fields.Mark(t, []int{i}), nil
					}
				}
			}
		case *ast.IndexExpr:
			t, err := resolve(n.X)
			if err != nil {
				return nil, err
			}
			if ptr, ok := t.Underlying().(*types.Pointer); ok {
				t = ptr.Elem()
			}
			if a, ok := t.Underlying().(*types.Array); ok {
				if i, ok := ConstantIndex(pkg, n.Index); ok && i >= 0 && i < a.Len() {
					p.Steps = append(p.Steps, PathStep{Index: i})
					return a.Elem(), nil
				}
			}
		}
		return nil, fmt.Errorf("invalid field or constant index in %q", path)
	}
	_, err = resolve(expr)
	return p, err
}

// ConstantIndex evaluates a constant integer index expression in pkg's scope.
func ConstantIndex(pkg *frontend.TypedPackage, e ast.Expr) (int64, bool) {
	info := types.Info{Types: make(map[ast.Expr]types.TypeAndValue)}
	if err := types.CheckExpr(pkg.Fset, pkg.Pkg, token.NoPos, e, &info); err != nil {
		return 0, false
	}
	val := info.Types[e].Value
	if val == nil || val.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(val)
}

// IndexConst returns an int64 IR constant for an array index.
func IndexConst(int64Ty ir.TypeID, i int64) ir.Const {
	return ir.Const{Type: int64Ty, Int: big.NewInt(i)}
}
