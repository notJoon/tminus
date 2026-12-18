package call_closure

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"github.com/notJoon/tminus/internal/eval_order"
	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// BinaryOps maps Go binary operator tokens to IR operators.
var BinaryOps = map[token.Token]ir.Op{
	token.ADD: ir.OpAdd, token.SUB: ir.OpSub, token.MUL: ir.OpMul, token.QUO: ir.OpQuo, token.REM: ir.OpRem,
	token.AND: ir.OpAnd, token.OR: ir.OpOr, token.XOR: ir.OpXor, token.AND_NOT: ir.OpAndNot,
	token.SHL: ir.OpShl, token.SHR: ir.OpShr,
	token.EQL: ir.OpEq, token.NEQ: ir.OpNe,
	token.LSS: ir.OpLt, token.LEQ: ir.OpLe, token.GTR: ir.OpGt, token.GEQ: ir.OpGe,
}

// AssignOp maps a compound assignment token (e.g. +=) to its corresponding IR operator.
// Compound assignment tokens have the same relative order as their binary operators.
func AssignOp(tok token.Token) ir.Op {
	return BinaryOps[tok-token.ADD_ASSIGN+token.ADD]
}

// IsString reports whether t's underlying type is a Go string.
func IsString(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// checkNodeOps rejects unsupported string operations even inside constant-folded expressions.
func checkNodeOps(pkg *frontend.TypedPackage, node ast.Node) error {
	info := pkg.Info
	var op ir.Op
	var spelling string
	var operands []ast.Expr
	switch n := node.(type) {
	case *ast.BinaryExpr:
		op, spelling, operands = BinaryOps[n.Op], n.Op.String(), []ast.Expr{n.X, n.Y}
	case *ast.AssignStmt:
		if n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
			op, spelling, operands = AssignOp(n.Tok), n.Tok.String(), n.Lhs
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
			if info.Types[n].Value == nil && !types.IsInterface(dst) && IsString(src) != IsString(dst) {
				spelling, operands = "conversion", []ast.Expr{n, n.Args[0]}
			}
		} else if builtin := eval_order.BuiltinName(info, n.Fun); builtin != "" && len(n.Args) > 0 {
			spelling = builtin
			switch builtin {
			case "new", "panic", "print", "println", "len":
				// These consume Go values without inspecting string bytes (len is modeled).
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
		if IsString(info.TypeOf(operand)) && op != ir.OpEq && op != ir.OpNe && op != ir.OpAdd {
			return fmt.Errorf("%s: unsupported string %s: only equality, length and concatenation are modeled", pkg.Fset.PositionFor(node.Pos(), false), spelling)
		}
	}
	return nil
}
