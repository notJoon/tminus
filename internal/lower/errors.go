package lower

import (
	"fmt"
	"go/ast"
	"go/types"

	"github.com/notJoon/tminus/internal/call_closure"
	"github.com/notJoon/tminus/internal/ir"
)

func (fb *funcBuilder) lowerError(c *ast.CallExpr, f *types.Func) ([]ir.Operand, error) {
	info := fb.l.pkg.Info
	if f.Pkg().Path() == "fmt" {
		if _, multi := info.TypeOf(c.Args[0]).(*types.Tuple); multi {
			return nil, fmt.Errorf("%s: unsupported multi-result formatting call", fb.l.pos(c))
		}
		for _, arg := range c.Args[1:] {
			if !call_closure.CanFormatErrorArg(info, &fb.l.types.worlds, arg) {
				return nil, fmt.Errorf("%s: unsupported formatting of %s: may invoke user methods", fb.l.pos(arg), info.TypeOf(arg))
			}
		}
	}
	if _, err := fb.exprList(c.Args); err != nil {
		return nil, err
	}
	payload, err := fb.l.types.lower(fb.l.sel.Opaque().Type())
	if err != nil {
		return nil, err
	}
	v, err := fb.coerceAt(c, ir.Const{Type: payload, Bool: true}, info.TypeOf(c))
	return []ir.Operand{v}, err
}
