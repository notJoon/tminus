package lower

import (
	"go/ast"
	"go/types"

	"github.com/notJoon/tminus/internal/ir"
)

func (fb *funcBuilder) table(e *ast.IndexExpr) *ast.CompositeLit {
	id, _ := e.X.(*ast.Ident)
	return fb.l.sel.Table(fb.l.pkg.Info.Uses[id])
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
	// Fresh locals already hold the zero value and false.
	dst, found := fb.tempLocal(ty), fb.tempLocal(boolean)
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
