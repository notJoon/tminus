package lower

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

var binaryOps = map[token.Token]ir.Op{
	token.ADD: ir.OpAdd, token.SUB: ir.OpSub, token.MUL: ir.OpMul, token.QUO: ir.OpQuo, token.REM: ir.OpRem,
	token.AND: ir.OpAnd, token.OR: ir.OpOr, token.XOR: ir.OpXor, token.AND_NOT: ir.OpAndNot,
	token.SHL: ir.OpShl, token.SHR: ir.OpShr,
	token.EQL: ir.OpEq, token.NEQ: ir.OpNe,
	token.LSS: ir.OpLt, token.LEQ: ir.OpLe, token.GTR: ir.OpGt, token.GEQ: ir.OpGe,
}

// A folded value and its source operator share the same lowering. Only after
// the operand sort admits the operator can the emitter use the constant.
type sourceExpr struct {
	op    ir.Op
	value constant.Value
}

type sourceExpressions map[ast.Node]sourceExpr

func (exprs sourceExpressions) lower(pkg *frontend.TypedPackage, node ast.Node) error {
	info := pkg.Info
	var op ir.Op
	var spelling string
	var operands []ast.Expr
	switch n := node.(type) {
	case *ast.BinaryExpr:
		op, spelling, operands = binaryOps[n.Op], n.Op.String(), []ast.Expr{n.X, n.Y}
	case *ast.AssignStmt:
		if n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
			// Compound assignment tokens have the same order as their binary operators.
			op = binaryOps[n.Tok-token.ADD_ASSIGN+token.ADD]
			spelling, operands = n.Tok.String(), n.Lhs
		}
	case *ast.IndexExpr:
		spelling, operands = "index", []ast.Expr{n.X}
	case *ast.SliceExpr:
		op, spelling, operands = ir.OpSlice, "slice", []ast.Expr{n.X}
	case *ast.RangeStmt:
		spelling, operands = "range", []ast.Expr{n.X}
	case *ast.CallExpr:
		if info.Types[n.Fun].IsType() && len(n.Args) == 1 {
			src, dst := info.TypeOf(n.Args[0]), info.TypeOf(n)
			if !types.IsInterface(dst) && isString(src) != isString(dst) {
				spelling, operands = "conversion", []ast.Expr{n, n.Args[0]}
			}
		} else if builtin := builtinName(info, n.Fun); builtin != "" && len(n.Args) > 0 {
			spelling = builtin
			switch builtin {
			case "new", "panic", "print", "println":
				// These consume Go values without inspecting their string content.
			case "copy":
				operands = n.Args[1:]
			case "append":
				if n.Ellipsis.IsValid() {
					operands = n.Args[1:]
				}
			default:
				operands = n.Args[:1]
			}
		}
	}
	for _, operand := range operands {
		if isString(info.TypeOf(operand)) && op != ir.OpEq && op != ir.OpNe {
			return fmt.Errorf("%s: unsupported string %s: only equality is modeled", pkg.Fset.PositionFor(node.Pos(), false), spelling)
		}
	}
	var value constant.Value
	if e, ok := node.(ast.Expr); ok {
		value = info.Types[e].Value
	}
	if value != nil || op != "" {
		exprs[node] = sourceExpr{op, value}
	}
	return nil
}
