package unsupported

import "github.com/notJoon/tminus/tm"

func VerifyName() {
	tm.Assert(name(nil) == "")
}

func VerifyWrongName() {
	tm.Expect("sat")
	tm.Assert(name(nil) == "x")
}

func VerifyShortCircuit() {
	tm.Assert(isNilOrNoPkg(nil))
}

func VerifyNested() {
	tm.Assert(!nested(nil))
}

func VerifyArgumentPanic() {
	tm.Expect("sat")
	discard(0)
	tm.Assert(true)
}

func VerifyTypeSwitchBreak() {
	tm.Assert(ts(0, false, 0) == 1)
	tm.Assert(ts(false, true, 0) == 2)
}

func VerifyDeadLabel(skip bool) {
	tm.Assume(skip)
	if !skip {
		dead(0)
	}
	tm.Assert(skip)
}

func VerifySkippedBoxing() {
	write(nil, nil, 0)
	tm.Assert(true)
}

func VerifyLiveLabel() {
	tm.Assert(liveLabel(true) == 2)
}
