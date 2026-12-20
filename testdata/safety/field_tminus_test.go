package safety

import "github.com/notJoon/tminus/tm"

func VerifyField(h Holder) {
	tm.Expect("sat")
	if h.P != nil {
		tm.Assert(h.P.X != 7)
	}
}

func VerifyFail(h struct{ p *int }) {
	tm.Expect("sat")
	tm.Assert(false)
}

func VerifyTwoBlanks(h struct {
	_ *int
	_ *int
}) {
	tm.Expect("sat")
	tm.Assert(false)
}

func VerifyPrivateProof(h struct {
	P     *int
	armed bool
}) {
	tm.Assume(h.armed)
	tm.Assert(h.armed)
}
