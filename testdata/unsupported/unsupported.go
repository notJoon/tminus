package unsupported

import (
	"go/types"
	"strconv"
)

func name(f *types.Func) string {
	if f == nil {
		return ""
	}
	return f.Pkg().Path()
}

func isNilOrNoPkg(f *types.Func) bool {
	return f == nil || f.Pkg() == nil
}

func hasPkg(p *types.Package) bool {
	return p != nil
}

func nested(f *types.Func) bool {
	return f != nil && hasPkg(f.Pkg())
}

func discard(d int) {
	strconv.Itoa(1 / d)
	panic("past unsupported call")
}

func ts(x any, c bool, s int) int {
	switch x.(type) {
	case int:
		return 1
	default:
		if c {
			break
		}
		_ = strconv.Itoa(s)
	}
	return 2
}

func dead(s int) int {
	_ = strconv.Itoa(s)
	x := 1
	goto L
L:
	return x
}

type stringer interface{ String() string }
type sink interface{ write(stringer) }
type localString int

func (localString) String() string { return "" }

func write(s sink, f *types.Func, _ localString) {
	if s != nil {
		s.write(f)
	}
}

func liveLabel(skip bool) int {
	if skip {
		goto L
	}
	_ = strconv.Itoa(0)
L:
	return 2
}
