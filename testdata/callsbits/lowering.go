package callsbits

type Flag bool
type Word uint8
type Cell struct{ x int }
type A [1]int

func Copy() {
	var s struct{ a int }
	t := s
	p := &s
	var other struct{ a int }
	other = t
	_, _ = p, other
}

func Condition() {
	var f Flag
	if f {
	}
}

func Index() {
	var a A
	_ = a[Word(0)]
}

func g(pp **Cell) int {
	var q *Cell
	*pp = q
	return 1
}

func Unsafe() {
	var c Cell
	p := &c
	pp := &p
	p.x = g(pp)
}

func pure() int { return 1 }

func Safe() {
	var c Cell
	p := &c
	_ = &p
	p.x = pure()
	var q *Cell
	p.x = g(&q)
}

func Ptr() *A {
	var a A
	return &a
}

func EchoWord(w Word) Word { return w }
