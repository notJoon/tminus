package callclosure

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

// MaxConstStringIndexLen bounds constant string lookup tables lowered as byte arrays.
const MaxConstStringIndexLen = 4096

// ConstStringIndexValue returns the compile-time string value of x when it is
// eligible for constant string byte indexing.
func ConstStringIndexValue(info *types.Info, x ast.Expr) (string, bool) {
	tv, ok := info.Types[ast.Unparen(x)]
	if !ok || tv.Value == nil || tv.Value.Kind() != constant.String {
		return "", false
	}
	s := constant.StringVal(tv.Value)
	if len(s) > MaxConstStringIndexLen {
		return "", false
	}
	return s, true
}

var binaryOps = map[token.Token]ir.Op{
	token.ADD: ir.OpAdd, token.SUB: ir.OpSub, token.MUL: ir.OpMul, token.QUO: ir.OpQuo, token.REM: ir.OpRem,
	token.AND: ir.OpAnd, token.OR: ir.OpOr, token.XOR: ir.OpXor, token.AND_NOT: ir.OpAndNot,
	token.SHL: ir.OpShl, token.SHR: ir.OpShr,
	token.EQL: ir.OpEq, token.NEQ: ir.OpNe,
	token.LSS: ir.OpLt, token.LEQ: ir.OpLe, token.GTR: ir.OpGt, token.GEQ: ir.OpGe,
}

// BinaryOp maps a Go binary operator token to its IR operator, or "" if unsupported.
func BinaryOp(tok token.Token) ir.Op {
	return binaryOps[tok]
}

// AssignOp maps a compound assignment token (e.g. +=) to its corresponding IR operator.
// Compound assignment tokens have the same relative order as their binary operators.
func AssignOp(tok token.Token) ir.Op {
	if tok < token.ADD_ASSIGN || tok > token.AND_NOT_ASSIGN {
		return ""
	}
	return binaryOps[tok-token.ADD_ASSIGN+token.ADD]
}

// checkNodeOps rejects unsupported string operations even inside constant-folded expressions.
func checkNodeOps(pkg *frontend.Package, node ast.Node) error {
	info := pkg.Info
	var op ir.Op
	var spelling string
	var operands []ast.Expr
	switch n := node.(type) {
	case *ast.BinaryExpr:
		op, spelling, operands = BinaryOp(n.Op), n.Op.String(), []ast.Expr{n.X, n.Y}
	case *ast.AssignStmt:
		if n.Tok != token.DEFINE && n.Tok != token.ASSIGN {
			op, spelling, operands = AssignOp(n.Tok), n.Tok.String(), n.Lhs
		}
	case *ast.IndexExpr:
		if _, ok := ConstStringIndexValue(info, n.X); !ok {
			spelling, operands = "index", []ast.Expr{n.X}
		}
	case *ast.SliceExpr:
		op, spelling, operands = ir.OpSlice, "slice", []ast.Expr{n.X}
	case *ast.RangeStmt:
		spelling, operands = "range", []ast.Expr{n.X}
	case *ast.CallExpr:
		spelling, operands = callStringOperands(info, n)
	}
	for _, operand := range operands {
		if frontend.IsString(info.TypeOf(operand)) && op != ir.OpEq && op != ir.OpNe && op != ir.OpAdd {
			return fmt.Errorf("%s: unsupported string %s: only equality, length and concatenation are modeled", pkg.Fset.PositionFor(node.Pos(), false), spelling)
		}
	}
	return nil
}

func callStringOperands(info *types.Info, call *ast.CallExpr) (string, []ast.Expr) {
	if info.Types[call.Fun].IsType() && len(call.Args) == 1 {
		src, dst := info.TypeOf(call.Args[0]), info.TypeOf(call)
		if info.Types[call].Value == nil && !types.IsInterface(dst) && frontend.IsString(src) != frontend.IsString(dst) {
			return "conversion", []ast.Expr{call, call.Args[0]}
		}
		return "", nil
	}
	builtin := frontend.BuiltinName(info, call.Fun)
	if builtin == "" || len(call.Args) == 0 {
		return "", nil
	}
	switch builtin {
	case "new", "panic", "print", "println", "len":
		// These consume Go values without inspecting string bytes (len is modeled).
		return builtin, nil
	case "copy":
		return builtin, call.Args[1:]
	case "append":
		if call.Ellipsis.IsValid() {
			return builtin, call.Args[1:]
		}
		return builtin, nil
	default:
		return builtin, call.Args[:1]
	}
}
