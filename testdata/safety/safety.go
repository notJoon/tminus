package safety

import "github.com/notJoon/tminus/tm"

func Branch(x int) int {
	if x == 7 {
		panic("seven")
	}
	return 10 / x
}

type Cell struct{ X int }

func (c *Cell) Read() int { return c.X }

func Aliases(a, b *int) {
	if a != nil && a == b && *a == 4 {
		panic("alias")
	}
}

func WithPremise(d int) int {
	tm.Assume(d != 0)
	return 10 / d
}

type hidden struct{}

func (*hidden) Ignore(_ []byte) {}

func Ignore(_ []byte) {}

func Unnamed([]byte) {}

func Divide(_ []byte, d int) int { return 10 / d }

func Unsupported(s []Cell) int { return len(s) }

// Cell.X and p may refer to the same storage.
func Overlap(c *Cell, p *int) bool { return c != nil && p == &c.X }

func EmptySliceIndex() int {
	var s []int
	return s[0]
}

func helper(d int) bool { return d != 0 }

func ImpurePremise(d int) {
	tm.Assume(helper(d) && -d < 3)
}
