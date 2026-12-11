package selection

import "math/bits"

type Word int

var derived = seed + 1
var seed = 3

func init() { seed++ }

func Count() int {
	return bits.OnesCount(uint(derived))
}

func Unused() { func() {}() }

const zero Word = 0

func Constant() int {
	x := zero
	return int(x)
}
