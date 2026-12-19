package inputstorage

func ConsistentWindow(s []byte) {
	if len(s) >= 2 {
		s[1] = 42
		if s[1:][0] != 42 {
			panic("lost element")
		}
	}
}

type ByteA byte
type ByteB byte

func DistinctBacking(a []ByteA, b []ByteB) {
	if len(a) > 0 && len(b) > 0 {
		a[0] = 0
		b[0] = 1
		if a[0] != 0 {
			panic("impossible")
		}
	}
}

var exposed [1]int

func Expose() []int { return exposed[:] }
func CheckExposed() {
	if exposed[0] != 0 {
		panic("modified")
	}
}

var bytes = []byte{0}
var allocated = new(int)
var destination = []byte{0}

func dropBytes() byte { destination = nil; return 1 }
func UpdateBytes()    { _ = len(append(bytes[:0], 1)) }
func CheckBytes() {
	if bytes[0] != 0 {
		panic("modified")
	}
}

func WordTypes(a []int, b []int64) {
	if len(a) > 0 && len(b) > 0 {
		a[0] = 0
		b[0] = 1
		if a[0] != 0 {
			panic("impossible")
		}
	}
}

func one() int { return 1 }

func StatelessAssignment(i *int) {
	var a [1]int
	if i != nil && *i == 0 {
		a[*i] = one()
	}
	_ = a
}
