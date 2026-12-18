package lower

import (
	"go/ast"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/ir"
)

// Only private package tables whose every use is an index read can be folded.
func (s *selector) constantTable(v *types.Var) *ast.CompositeLit {
	init := s.initializers[v]
	if init == nil || v.Exported() {
		return nil
	}
	m, ok := v.Type().Underlying().(*types.Map)
	if !ok || !harnessScalar(m.Key()) {
		return nil
	}
	lit, ok := init.Rhs.(*ast.CompositeLit)
	if !ok {
		return nil
	}
	info := s.pkg.Info
	for _, entry := range lit.Elts {
		pair := entry.(*ast.KeyValueExpr)
		if info.Types[pair.Key].Value == nil {
			return nil
		}
		if info.Types[pair.Value].Value != nil && harnessScalar(m.Elem()) {
			continue
		}
		st, ok := pair.Value.(*ast.CompositeLit)
		if !ok {
			return nil
		}
		if _, ok := m.Elem().Underlying().(*types.Struct); !ok {
			return nil
		}
		for _, field := range st.Elts {
			if kv, ok := field.(*ast.KeyValueExpr); ok {
				field = kv.Value
			}
			if info.Types[field].Value == nil || !harnessScalar(info.TypeOf(field)) {
				return nil
			}
		}
	}
	safe := true
	for _, file := range s.pkg.Files {
		ast.PreorderStack(file, nil, func(n ast.Node, stack []ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok || info.Uses[id] != v {
				return safe
			}
			index, ok := stack[len(stack)-1].(*ast.IndexExpr)
			if !ok || index.X != id {
				safe = false
				return false
			}
			for i := len(stack) - 2; i >= 0; i-- {
				switch parent := stack[i].(type) {
				case *ast.ParenExpr:
					continue
				case *ast.AssignStmt:
					safe = !slices.ContainsFunc(parent.Lhs, func(e ast.Expr) bool { return ast.Unparen(e) == index })
				case *ast.IncDecStmt:
					safe = false
				case *ast.RangeStmt:
					safe = parent.X == index
				}
				break
			}
			return safe
		})
		if !safe {
			return nil
		}
	}
	return lit
}

func (fb *funcBuilder) table(e *ast.IndexExpr) *ast.CompositeLit {
	id, _ := e.X.(*ast.Ident)
	return fb.l.tables[fb.l.pkg.Info.Uses[id]]
}

func (fb *funcBuilder) tableLookup(e *ast.IndexExpr, lit *ast.CompositeLit) ([]ir.Operand, error) {
	key, err := fb.evalExpr(e.Index)
	if err != nil {
		return nil, err
	}
	m := fb.l.pkg.Info.TypeOf(e.X).Underlying().(*types.Map)
	ty, err := fb.l.types.lower(m.Elem())
	if err != nil {
		return nil, err
	}
	boolean := fb.l.types.boolType()
	dst, found := fb.tempLocal(ty), fb.tempLocal(boolean)
	fb.emit(ir.Assign{Origin: fb.at(e), Dst: dst, Src: fb.load(e, ty, fb.tempLocal(ty))}, ir.Assign{Origin: fb.at(e), Dst: found, Src: ir.Const{Type: boolean}})
	// A specialization's type information covers only the function literal.
	caller := fb.l.pkg
	fb.l.pkg = fb.l.types.pkg
	defer func() { fb.l.pkg = caller }()
	for _, entry := range lit.Elts {
		pair := entry.(*ast.KeyValueExpr)
		k, err := fb.evalExpr(pair.Key)
		if err != nil {
			return nil, err
		}
		val, err := fb.evalExpr(pair.Value)
		if err != nil {
			return nil, err
		}
		match := fb.emitEval(e, ir.OpEq, boolean, key, k)
		fb.emitIf(e, match, ir.Block{
			ir.Assign{Origin: fb.at(e), Dst: dst, Src: val},
			ir.Assign{Origin: fb.at(e), Dst: found, Src: ir.Const{Type: boolean, Bool: true}},
		}, nil)
	}
	return []ir.Operand{fb.load(e, ty, dst), fb.load(e, boolean, found)}, nil
}
