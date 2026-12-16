package bounds

import "github.com/notJoon/tminus/tm"

func VerifyExpand() {
	s := make([]int, 1, 2)
	t := s[1:]
	t = t[:1]
	t[0] = 7
	tm.Assert(Expand() == 2)
	tm.Assert(len(s[:]) == 1)
	tm.Assert(cap(t) == 1)
	tm.Assert(s[:2][1] == 7)
}

func VerifyDynamic(n int) {
	tm.Assume(n >= 1 && n <= 5)
	s := make([]int, n, n+1)
	t := s[n-1 : n+1]
	t[0] = 7
	tm.Assert(len(t) == 2 && cap(t) == 2)
	tm.Assert(s[:n][n-1] == 7)
}

func VerifyNegativeMake() {
	tm.Expect("sat")
	n := -1
	s := make([]int, n)
	tm.Assert(len(s) >= 0)
}

func VerifyNegativeSlice() {
	tm.Expect("sat")
	n := -1
	s := make([]int, 1)
	tm.Assert(len(s[:n]) >= 0)
}

func VerifyEmpty(s string) {
	tm.Assert((len(s) == 0) == (s == ""))
}

func VerifyMixed(x, y uint8) {
	tm.Expect("sat")
	v := x / 3
	tm.Assert((v ^ y) == v)
}

func VerifyOverCapacity() {
	tm.Expect("sat")
	s := make([]int, 1, 2)
	tm.Assert(len(s[1:][:2]) == 2)
}

func VerifyCopy(n int) {
	tm.Assume(n >= 2 && n < 5)
	s := make([]int, n)
	s[0] = 7
	m := copy(s[1:], s)
	tm.Assert(m == n-1 && s[1] == 7)
}

func VerifySelectedSlice(flag bool) {
	n, a, b := SelectSlice(flag)
	tm.Assert((flag && n == 2 && a == 1 && b == 9) || (!flag && n == 1 && a == 9 && b == 3))
}
