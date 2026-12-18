package callclosure

import (
	"go/token"
	"testing"

	"github.com/notJoon/tminus/internal/ir"
)

func TestAssignOp(t *testing.T) {
	if got := AssignOp(token.LBRACE); got != "" {
		t.Errorf("AssignOp(LBRACE) = %q, want empty", got)
	}
	if got := AssignOp(token.ADD_ASSIGN); got != ir.OpAdd {
		t.Errorf("AssignOp(ADD_ASSIGN) = %q, want %q", got, ir.OpAdd)
	}
}
