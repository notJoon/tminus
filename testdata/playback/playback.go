// Package playback holds scan targets whose counterexamples need composite inputs natively.
package playback

type Bytes = []byte

type Rec struct {
	secret int
	buf    [3]byte
	Data   []int
}

func Shared(a, b []byte) {
	if len(a) == 1 && len(b) == 1 && cap(a) == 1 && cap(b) == 1 {
		a[0] = 0
		b[0] = 1
		if a[0] == 1 {
			panic("shared")
		}
	}
}

func Offset(a, b []int) {
	if len(a) == 1 && len(b) == 2 && cap(a) < 4 && cap(b) < 4 {
		b[1] = 5
		if a[0] == 5 {
			panic("offset")
		}
	}
}

func SlicePtr(p *[]byte) {
	if p != nil && len(*p) == 2 && cap(*p) == 2 && (*p)[1] == 8 {
		panic("slice pointer")
	}
}

func (r Rec) Check() {
	if r.secret == 7 && r.buf[2] == 9 && len(r.Data) == 1 && cap(r.Data) == 1 && r.Data[0] == -4 {
		panic("record")
	}
}

func Capacity(b Bytes) {
	if len(b) == 1 && cap(b) == 5 && b[:5][4] == 9 {
		panic("capacity")
	}
}

func Far(s []byte) {
	if len(s) == 40 && cap(s) == 40 && s[35] == 3 {
		panic("far")
	}
}

func Distinct(a, b string) {
	if a != b && len(a) == 2 && len(b) == 2 {
		panic("distinct")
	}
}

var divisor = 1

func Ratio(x int) int { return 1 / (divisor - x) }
