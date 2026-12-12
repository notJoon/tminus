package lower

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

type resolvedPath struct {
	root     string
	rootType types.Type
	steps    []pathStep
}

type pathStep struct {
	field bool
	index int64
}

func resolvePath(pkg *frontend.TypedPackage, decls map[string]types.Type, fields *fieldUses, path string) (resolvedPath, error) {
	var p resolvedPath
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
			p.root, p.rootType = n.Name, t
			return t, nil
		case *ast.SelectorExpr:
			t, err := resolve(n.X)
			if err != nil {
				return nil, err
			}
			if st := fieldStruct(t); st != nil {
				for i := range st.NumFields() {
					f := st.Field(i)
					if f.Name() == n.Sel.Name {
						p.steps = append(p.steps, pathStep{field: true, index: int64(i)})
						return fields.mark(t, []int{i}), nil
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
				if i, ok := constantIndex(pkg, n.Index); ok && i >= 0 && i < a.Len() {
					p.steps = append(p.steps, pathStep{index: i})
					return a.Elem(), nil
				}
			}
		}
		return nil, fmt.Errorf("invalid field or constant index in %q", path)
	}
	_, err = resolve(expr)
	return p, err
}

func constantIndex(pkg *frontend.TypedPackage, e ast.Expr) (int64, bool) {
	var v constant.Value
	if lit, ok := e.(*ast.BasicLit); ok {
		v = constant.MakeFromLiteral(lit.Value, lit.Kind, 0)
	} else {
		info := types.Info{Types: make(map[ast.Expr]types.TypeAndValue)}
		if types.CheckExpr(pkg.Fset, pkg.Pkg, token.NoPos, e, &info) == nil {
			v = info.Types[e].Value
		}
	}
	if v == nil || v.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(v)
}

type specPlace struct {
	place ir.Place
	ty    ir.TypeID
	name  string
}

func (sb *specBuilder) fieldPath(field, path string, writing bool) (specPlace, error) {
	resolved := sb.paths[path]
	slot := sb.decls[resolved.root]
	p := specPlace{ir.Local{Local: slot.local}, slot.ty, resolved.root}
	t := resolved.rootType
	for _, step := range resolved.steps {
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			v := sb.loadAt(sb.specOrigin(field), p.ty, p.place)
			if writing {
				sb.trapAt(sb.specOrigin(field), ir.TrapNilDeref, ir.OpEq, v, ir.Const{Type: p.ty})
			}
			p.place = ir.Deref{Ptr: v}
			t = ptr.Elem()
		}
		if step.field {
			i := int(step.index)
			p.name += "." + fieldStruct(t).Field(i).Name()
			var err error
			p.place, t, err = sb.selectionPath(nil, p.place, t, []int{i})
			if err != nil {
				return p, err
			}
		} else {
			p.place = ir.Index{Base: p.place, Index: ir.Const{Type: sb.int64Type(), Int: big.NewInt(step.index)}}
			p.name += fmt.Sprintf(".%d", step.index)
			t = t.Underlying().(*types.Array).Elem()
		}
		var err error
		p.ty, err = sb.l.lowerType(t)
		if err != nil {
			return p, err
		}
	}
	return p, nil
}
