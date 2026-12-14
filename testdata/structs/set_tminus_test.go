package structs

import "github.com/notJoon/tminus/tm"

func VerifySetTwice(x Op) {
	var i Inner
	i.Set(x)
	saved := i.X
	i.X = 0
	i.Set(7)
	tm.Assert(saved == x)
	tm.Assert(i.X == 7)
}

func VerifySliceLengths() {
	var a [4]int
	var empty []int
	view := a[1:3]
	tm.Assert(len(empty) == 0)
	tm.Assert(len(view) == 2)
	tm.Assert(len(a[3:3]) == 0)
}
