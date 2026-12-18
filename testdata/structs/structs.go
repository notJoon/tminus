package structs

type Op uint8
type cell struct{ Op Op }

func Scalar(x Op) Op {
	var a [1]Op
	var c cell
	a[0] = x
	c.Op = a[0]
	return c.Op
}

type Bytes [2]Op
type Inner struct {
	Bytes
	X Op
}
type Outer struct{ Inner }

func (b Bytes) First() Op { return b[0] }
func Embedded(x Op) Op {
	var o Outer
	o.X = x
	o.Bytes[0] = o.X
	return o.First()
}
func MayPanic(x Op) Op {
	if x == 0 {
		panic(x)
	}
	return x
}

type debugging bool

const debug debugging = false

func debugOnly() { defer func() {}() }

func Constant(x Op) Op {
	if debug {
		debugOnly()
	}
	return x
}
func Mode(x Op) Op { return x + mode }

type Links struct {
	A, B  *Op
	Inner Inner
}

func Link(m *Links, a, b *Op) {
	m.A = a
	m.B = b
}

func (i *Inner) Set(x Op) { i.X = x }
func PromotedWrite(x Op) Op {
	var o Outer
	o.Set(x)
	return o.X
}

func Slice(x Op) Op {
	var src, dst [1]Op
	src[0] = x
	copy(dst[:], src[:])
	return dst[0]
}
func Empty(b Bytes) bool { return b == Bytes{} }
func Stop(m *Links) Op {
	m.Inner.X = 5
	panic("stop")
}
func Divide(x Op) Op { return 1 / x }

type PointerOuter struct{ *Inner }

func PointerEmbedded(x Op) Op {
	var i Inner
	var p PointerOuter
	p.Inner = &i
	p.Set(x)
	return i.X
}

func MakeOuter(x Op) Outer {
	var o Outer
	o.Bytes[0] = x
	return o
}
func ReturnedReceiver(x Op) Op { return MakeOuter(x).First() }
func At(i int) Op              { var b Bytes; return b[i] }

func PanicDivide(x int) { panic(1 / x) }

func (m *Links) bump() Op {
	m.Inner.X = 7
	return m.Inner.X
}

func PanicBump(m *Links) { panic(m.bump()) }

type View struct{ Items []int }
type ViewHolder struct{ View *View }

func Capture(h *ViewHolder, a *[36]int) ([]int, []int) {
	var v View
	v.Items = a[1:3]
	h.View = &v
	return a[2:2], a[:]
}

func PositionalLiteral(m *Links, x Op) Op {
	v := struct{ Ignored, Kept Op }{m.bump(), x}
	return v.Kept
}

func Unwind(m *Links, direct bool) Op {
	defer func() { m.Inner.X++ }()
	if direct {
		m.Inner.X = 1
		panic("direct")
	}
	defer PanicBump(m)
	Stop(m)
	return 0
}

func DeferredResult(flag bool) (r Op) {
	defer func() { r++ }()
	if flag {
		return 3
	}
	defer func() { r *= 2 }()
	return 4
}

type Z = struct{}

func Fresh() *Z { return &Z{} }

func FreshIsNil() bool {
	p := Fresh()
	return p == (*struct{})(nil)
}
