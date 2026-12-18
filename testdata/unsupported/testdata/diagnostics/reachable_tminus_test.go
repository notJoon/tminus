package diagnostics

import (
	"go/types"

	"github.com/notJoon/tminus/tm"
)

func VerifyReachable() {
	tm.Assert(path(&types.Func{}) == "")
}
