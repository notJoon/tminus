package diagnostics

import (
	"strconv"

	"github.com/notJoon/tminus/tm"
)

func VerifyUnsupported(d int) {
	tm.Assert(strconv.Itoa(d) != "")
}

func VerifyContradiction(d int) {
	tm.Assume(d == 0)
	tm.Assume(d != 0)
	tm.Assert(false)
}
