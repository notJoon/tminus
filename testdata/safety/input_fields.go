package safety

func FieldAlias(h struct{ A, B *int }, p *int) {
	if h.A != nil && h.B != nil && p != nil {
		*h.A = 1
		*h.B = 2
		*p = 3
		if *h.A == 3 && *h.B == 3 {
			panic("shared")
		}
	}
}

func FieldSlice(h struct {
	P *int
	S []int
}) int {
	return len(h.S)
}

var fieldGlobal Cell

func FieldInterior(h struct{ P *int }) int { return fieldGlobal.X }

func SecondField(h *Holder) int { return h.P.X }

type node struct{ Next *node }

func RecursiveField(h struct{ Head *node }) bool { return h.Head == nil }

func PrivateField(h struct{ hidden Holder }) { FieldSeven(h.hidden) }

func ArrayField(h struct{ Array *[2]int }) int {
	if h.Array == nil {
		return 0
	}
	return h.Array[0]
}

func SliceField(h struct{ S *[]int }) int {
	if h.S == nil {
		return 0
	}
	return len(*h.S)
}

func MixedBlank(h struct {
	_ *int
	P *uint
}) bool {
	return h.P == nil
}

func PrivateSibling(h struct {
	P     *int
	armed bool
}) {
	if h.armed {
		panic("armed")
	}
}
