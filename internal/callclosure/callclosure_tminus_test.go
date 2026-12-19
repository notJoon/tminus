package callclosure

import (
	"go/token"

	"github.com/notJoon/tminus/internal/ir"
	"github.com/notJoon/tminus/tm"
)

func isCompoundAssign(tok token.Token) bool {
	return tok >= token.ADD_ASSIGN && tok <= token.AND_NOT_ASSIGN
}

func isArithToken(tok token.Token) bool {
	return tok >= token.ADD && tok <= token.AND_NOT
}

func isComparisonOp(op ir.Op) bool {
	return op == ir.OpEq || op == ir.OpNe || op == ir.OpLt || op == ir.OpLe || op == ir.OpGt || op == ir.OpGe
}

// BinaryOp supports exactly the arithmetic, bitwise, shift and comparison tokens.
// Logical && and || have no IR op because lowering turns them into If.
func VerifyBinaryOpSupportedSet(tok token.Token) {
	got := BinaryOp(tok) != ""
	want := isArithToken(tok) ||
		tok == token.EQL || tok == token.NEQ ||
		tok == token.LSS || tok == token.LEQ ||
		tok == token.GTR || tok == token.GEQ
	tm.Assert(got == want)
}

// Each compound assignment token maps to a non-comparison IR op.
func VerifyAssignOpMatchesBinaryOp(tok token.Token) {
	tm.Assume(isCompoundAssign(tok))
	op := AssignOp(tok)
	tm.Assert(op != "")
	tm.Assert(!isComparisonOp(op))
}

// Concrete values pinning the ends and middle of the compound assignment range.
func VerifyAssignOpConcrete() {
	tm.Assert(AssignOp(token.ADD_ASSIGN) == ir.OpAdd)
	tm.Assert(AssignOp(token.REM_ASSIGN) == ir.OpRem)
	tm.Assert(AssignOp(token.SHR_ASSIGN) == ir.OpShr)
	tm.Assert(AssignOp(token.AND_NOT_ASSIGN) == ir.OpAndNot)
}

func VerifyNilErrorConstructor() {
	tm.Assert(!ErrorConstructor(nil))
}
