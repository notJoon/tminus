package inputstorage

import "github.com/notJoon/tminus/tm"

func VerifyGlobalSlice(s []byte) {
	tm.Expect("sat")
	if len(s) > 0 {
		bytes[0] = 0
		s[0] = 1
		tm.Assert(bytes[0] == 0)
	}
}

func VerifyGlobalWindowBound(s []byte) {
	if len(s) > 1 {
		bytes[0] = 0
		s[0] = 1
		tm.Assert(bytes[0] == 0)
	}
}

func VerifyGlobalArray(s []int) {
	tm.Expect("sat")
	if len(s) > 0 {
		exposed[0] = 0
		s[0] = 1
		tm.Assert(exposed[0] == 0)
	}
}

func VerifyGlobalPointee(p *int) {
	tm.Expect("sat")
	*allocated = 0
	if p != nil {
		*p = 1
	}
	tm.Assert(*allocated == 0)
}

func VerifySliceAssignmentOrder() {
	destination[0] = dropBytes()
	tm.Assert(true)
}
