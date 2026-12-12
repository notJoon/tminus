package lowering

type Kind interface{ kind() }
type First int
type Second int

func (First) kind()  {}
func (Second) kind() {}

const one First = 1
const other Second = 1

func classify(k Kind) int {
	switch k {
	case one:
		return 1
	case other:
		return 2
	case nil:
		return 3
	}
	return 0
}

func Compare(x First) (int, bool, int, int) {
	var k Kind = x
	return classify(k), one == k && k != other, classify(other), classify(nil)
}

func Outside(k Kind) bool { return k == other }
