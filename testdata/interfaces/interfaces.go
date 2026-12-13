package interfaces

type Score interface{ Score() int }
type Node interface {
	Score
	Next() Node
}
type Low int
type High int

func (Low) Score() int    { return 3 }
func (High) Score() int   { return 7 }
func (v Low) Next() Node  { return v }
func (v High) Next() Node { return v }

type Record struct{ Value Node }

func Classify(r Record) int {
	switch v := r.Value.(type) {
	case nil:
		return 0
	case Low:
		return 1
	case High:
		return v.Score()
	default:
		return -1
	}
}
func TestLow(v Node) (Low, bool) { n, ok := v.(Low); return n, ok }
func RequireLow(v Node) Low      { return v.(Low) }
func Read(v Node) int            { return v.Score() }
func NilError(e error) bool      { return e == nil }
func Chain(v Node, n int) int {
	if n == 0 {
		return v.Score()
	}
	return Chain(v.Next(), n-1)
}

type Unknown interface{ Fetch() int }

func Fetch(v Unknown) int { return v.Fetch() }
func Box(x Low) Node      { return x }
func Nil() Node           { return nil }

type Mid struct{ Low }

func (v Mid) Next() Node { return v }

type A struct{ Low }
type B struct{ Low }

func ReadScore(v Score) int { return v.Score() }

type Recur interface{ Walk(int) Recur }
type Leaf int

func (v Leaf) Walk(n int) Recur {
	if n == 0 {
		return v
	}
	var next Recur = v
	return next.Walk(n - 1)
}
func Walk(v Recur, n int) Recur { return v.Walk(n) }

func Builtin(v any) int {
	switch v.(type) {
	case int:
		return 1
	case int64:
		return 2
	case string:
		return 3
	default:
		return 0
	}
}
func BoxString(s string) any { return any(s) }

func PointerNil(v *Low) bool {
	var x Score = v
	_, ok := x.(*Low)
	return ok && x != nil
}
func AsScore(v Node) bool {
	_, ok := v.(Score)
	return ok
}
func TypedNil() bool { return PointerNil(nil) }
func Break(v Node) int {
	switch v.(type) {
	case High:
		break
	default:
		return 0
	}
	return 1
}

type Link struct{ Next *Link }

func linkResult() any { return nil }
func EndLink() bool {
	v, ok := linkResult().(*Link)
	return !ok || v == nil || v.Next == nil
}

func BoxedLow() Low {
	v, _ := Box(0).(Low)
	return v
}

type Holder struct{ P *int }

func (h Holder) Score() int {
	if h.P == nil {
		return 0
	}
	return *h.P
}

func HolderScore(v Score) int { return v.Score() }

func HasLowPointer(v any) bool {
	p, ok := v.(*Low)
	return ok && p != nil
}

func AnyAsScore(v any) bool {
	_, ok := v.(Score)
	return ok
}

func MergedHolder(b bool) bool {
	var h Holder
	var v any
	if b {
		v = h
	} else {
		n := 1
		h.P = &n
		v = h
	}
	return v.(Holder).P == nil
}
