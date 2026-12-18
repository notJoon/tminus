package callclosure

import (
	"go/ast"
	"go/types"
	"slices"

	"github.com/notJoon/tminus/internal/frontend"
)

// Only private package tables whose every use is an index read can be folded.
func (s *selector) constantTable(v *types.Var) *ast.CompositeLit {
	init := s.initializers[v]
	if init == nil || v.Exported() {
		return nil
	}
	m, ok := v.Type().Underlying().(*types.Map)
	if !ok || !frontend.IsScalar(m.Key()) {
		return nil
	}
	lit, ok := init.Rhs.(*ast.CompositeLit)
	if !ok || !isConstantMapLit(s.pkg.Info, m, lit) || !s.isReadOnlyTable(v) {
		return nil
	}
	return lit
}

func isConstantMapLit(info *types.Info, m *types.Map, lit *ast.CompositeLit) bool {
	for _, entry := range lit.Elts {
		pair := entry.(*ast.KeyValueExpr)
		if info.Types[pair.Key].Value == nil {
			return false
		}
		if info.Types[pair.Value].Value != nil && frontend.IsScalar(m.Elem()) {
			continue
		}
		st, ok := pair.Value.(*ast.CompositeLit)
		if !ok {
			return false
		}
		if _, ok := m.Elem().Underlying().(*types.Struct); !ok {
			return false
		}
		for _, field := range st.Elts {
			if kv, ok := field.(*ast.KeyValueExpr); ok {
				field = kv.Value
			}
			if info.Types[field].Value == nil || !frontend.IsScalar(info.TypeOf(field)) {
				return false
			}
		}
	}
	return true
}

func (s *selector) isReadOnlyTable(v *types.Var) bool {
	info := s.pkg.Info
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
			return false
		}
	}
	return true
}
