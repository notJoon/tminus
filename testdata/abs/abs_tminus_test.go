package abs

import "github.com/notJoon/tminus/tm"

func VerifyAbs(x int) {
	tm.Expect("sat")
	tm.Assert(Abs(x) >= 0)
}
