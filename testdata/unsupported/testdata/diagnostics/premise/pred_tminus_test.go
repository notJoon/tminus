package premise

import "github.com/notJoon/tminus/tm"

func VerifyPredicate(x int) {
	tm.Assume(pred(x))
	tm.Assert(true)
}
