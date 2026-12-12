package callsbits

import "math/bits"

type Cell [1]int

func (c *Cell) advance() int {
	c[0]++
	return c[0]
}
func (c Cell) read() int { return c[0] }
func pair(a, b int) int  { return 10*a + b }
func Sequence(run bool) int {
	var c Cell
	if run {
		return pair(c.advance(), c.advance())
	}
	return c.read()
}
func ReadAroundCall() int {
	var c Cell
	before := c.read()
	c.advance()
	return pair(before, c.read())
}
func SimpleSequenceCall() int { return pair(1, 2) + 3 }
func PointerRead(c *Cell) int {
	c[0] = 5
	return c.read()
}
func named(x int) (a, b int) {
	a += x
	return
}
func forward(x int) (int, int) { return named(x) }
func Multiple() int {
	a, b := forward(3)
	b, a = forward(a + 1)
	return pair(a, b)
}
func Logic(x, y uint8) uint8 {
	a := x & y
	a |= x ^ y
	a &^= y
	return a
}
func Shift(x int8, n int) int8 {
	x >>= n
	return x
}
func Wide(x uint8, n uint64) uint8          { return (x << n) | (x >> n) }
func Add(x, y, c uint64) (uint64, uint64)   { return bits.Add64(x, y, c) }
func Sub(x, y, c uint64) (uint64, uint64)   { return bits.Sub64(x, y, c) }
func Mul(x, y uint64) (uint64, uint64)      { return bits.Mul64(x, y) }
func Div(x, y, d uint64) (uint64, uint64)   { return bits.Div64(x, y, d) }
func Div32(x, y, d uint32) (uint32, uint32) { return bits.Div32(x, y, d) }
func Length(x uint64) (int, int)            { return bits.Len64(x), bits.LeadingZeros64(x) }

func NilRead() int {
	var c *Cell
	return c.read()
}

type Word uint8

func (w *Word) flip(mask Word)     { *w ^= mask }
func (w Word) shifted(n uint) Word { return w << n }
func WordMethod() Word {
	var w Word
	w.flip(3)
	return w.shifted(1)
}

func Operators(x, y uint8) (a, b, c, d uint8) {
	a, b, c, d = x, x, x, x
	a &= y
	b |= y
	c ^= y
	d &^= y
	return
}

func observed(first, read, last int) int { return 100*first + 10*read + last }
func ConditionalCallSequence(run bool) int {
	var c Cell
	if run {
		return observed(c.advance(), c[0], c.advance())
	}
	return c[0]
}

func ConstantCount(x int8) int8 {
	x >>= 2.0
	return x >> 18446744073709551615
}

func Indexed(i int8, read bool) int64 {
	var a [2]int8
	a[1] = -7
	if read {
		return int64(a[i])
	}
	return 0
}

func FreshArrays() int {
	a, b := &[1]int{}, &[1]int{}
	a[0] = 7
	return b[0]
}

func CopyOverlap() int {
	var a [4]int
	for i := 0; i < 4; i++ {
		a[i] = i + 1
	}
	n := copy(a[1:], a[:])
	return 100*n + 10*a[2] + a[3]
}

func LoopSum(stop int) int {
	sum := 0
	for i := 0; i < 4; i++ {
		if i == stop {
			break
		}
		if i == 1 {
			continue
		}
		sum += i
	}
	return sum
}

func LoopGuard(d int) int {
	for 1/d > 0 {
		return 1
	}
	return 0
}
