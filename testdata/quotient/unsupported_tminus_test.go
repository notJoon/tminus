package semantics

import (
	"strconv"

	"github.com/notJoon/tminus/tm"
)

func VerifyUnsupported(d int) {
	tm.Assert(strconv.Itoa(d) != "")
}
