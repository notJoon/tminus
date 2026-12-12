package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"math/big"

	"github.com/notJoon/tminus/internal/ir"
)

type specPlace struct {
	place ir.Place
	ty    ir.TypeID
	name  string
}

func (sb *specBuilder) fieldPath(field, path string, writing bool) (specPlace, error) {
	e, err := parser.ParseExpr(path)
	if err != nil {
		return specPlace{}, err
	}
	var resolve func(ast.Expr) (specPlace, error)
	resolve = func(e ast.Expr) (specPlace, error) {
		var x ast.Expr
		switch n := e.(type) {
		case *ast.Ident:
			slot, ok := sb.decls[n.Name]
			if !ok {
				return specPlace{}, fmt.Errorf("unknown decl %q", n.Name)
			}
			return specPlace{ir.Local{Local: slot.local}, slot.ty, n.Name}, nil
		case *ast.SelectorExpr:
			x = n.X
		case *ast.IndexExpr:
			x = n.X
		default:
			return specPlace{}, fmt.Errorf("invalid field path %q", path)
		}
		p, err := resolve(x)
		if err != nil {
			return p, err
		}
		if ptr, ok := sb.l.baseType(p.ty).(ir.PointerType); ok {
			v := sb.loadAt(sb.specOrigin(field), p.ty, p.place)
			if writing {
				ty := sb.l.intern(ir.BoolType{})
				dst := sb.allocValue(ty)
				sb.emit(ir.Eval{Origin: sb.specOrigin(field), Dst: dst, Op: ir.OpEq, Type: ty, Args: []ir.Operand{v, ir.Const{Type: p.ty}}})
				sb.emit(ir.Trap{Origin: sb.specOrigin(field), Kind: ir.TrapNilDeref, Cond: ir.Value{ID: dst}})
			}
			p.place = ir.Deref{Ptr: v}
			p.ty = ptr.Elem
		}
		switch n := e.(type) {
		case *ast.SelectorExpr:
			if st, ok := sb.l.baseType(p.ty).(ir.StructType); ok {
				for i, f := range st.Fields {
					if f.Name == n.Sel.Name {
						return specPlace{ir.FieldOf{Base: p.place, Field: i}, f.Type, p.name + "." + f.Name}, nil
					}
				}
			}
		case *ast.IndexExpr:
			a, ok := sb.l.baseType(p.ty).(ir.ArrayType)
			if ok {
				info := types.Info{Types: make(map[ast.Expr]types.TypeAndValue)}
				if err := types.CheckExpr(sb.l.pkg.Fset, sb.l.pkg.Pkg, token.NoPos, n.Index, &info); err == nil {
					tv := info.Types[n.Index]
					if tv.Value != nil && tv.Value.Kind() == constant.Int {
						i, ok := constant.Int64Val(tv.Value)
						if ok && i >= 0 && i < a.Len {
							return specPlace{ir.Index{Base: p.place, Index: ir.Const{Type: sb.int64Type(), Int: big.NewInt(i)}}, a.Elem, fmt.Sprintf("%s.%d", p.name, i)}, nil
						}
					}
				}
			}
		}
		return specPlace{}, fmt.Errorf("invalid field or constant index in %q", path)
	}
	if _, ok := e.(*ast.Ident); ok {
		return specPlace{}, fmt.Errorf("expected field or index in %q", path)
	}
	return resolve(e)
}
