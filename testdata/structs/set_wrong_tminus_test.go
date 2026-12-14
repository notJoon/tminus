//go:build tminus_negative

package structs

import "github.com/notJoon/tminus/tm"

func VerifySetFieldWrong(x, a Op) {
	tm.Assert(!fieldWrites(x, a))
}
