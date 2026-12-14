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
