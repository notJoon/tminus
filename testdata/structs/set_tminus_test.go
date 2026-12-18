package structs

import (
	"errors"

	"github.com/notJoon/tminus/tm"
)

func VerifySetTwice(x Op) {
	var i Inner
	i.Set(x)
	saved := i.X
	i.X = 0
	i.Set(7)
	tm.Assert(saved == x)
	tm.Assert(i.X == 7)
}

func VerifySliceLengths() {
	var a [4]int
	var empty []int
	view := a[1:3]
	tm.Assert(len(empty) == 0)
	tm.Assert(len(view) == 2)
	tm.Assert(len(a[3:3]) == 0)
}

func VerifySliceIndex(i int) {
	tm.Assume(i >= 0 && i < 2)
	var a [4]int
	s := a[1:3]
	saved := s
	s, s[0] = a[0:1], 29
	before := a[1]
	saved[i] = 17
	tm.Assert(before == 29)
	tm.Assert(a[i+1] == 17)
	tm.Assert(s[0] == 0)
}

func VerifyKeyedLiteral(x Op) {
	a := &Inner{X: x}
	b := &Inner{X: 7, Bytes: Bytes{}}
	initial := b.X
	b.X = 0
	tm.Assert(initial == 7)
	tm.Assert(a.X == x)
	tm.Assert(a.Bytes[0] == 0)
	tm.Assert(b.X == 0)
}

func fieldWrites(x, a Op) bool {
	var m Links
	m.Inner.Bytes[1] = 3
	written := m.Inner.Bytes[1]
	m.Inner.Bytes[1] = x
	m.A = &a
	return written == 3 && m.Inner.Bytes[1] == x && m.A == &a
}

func VerifySetField(x, a Op) {
	tm.Assert(fieldWrites(x, a))
}

func VerifySetFieldWrong(x, a Op) {
	tm.Expect("sat")
	tm.Assert(!fieldWrites(x, a))
}

func VerifyInputDistinctFromLocal(p *int) {
	var local int
	tm.Assert(p != &local)
}

func VerifyInputDistinctFromLocalWrong(p *int) {
	tm.Expect("sat")
	var local int
	tm.Assert(p == &local)
}

func VerifySharedInputs(p, q *int) {
	tm.Assume(p != nil && p == q)
	*p = 7
	tm.Assert(*q == 7)
}

func VerifySharedInputsWrong(p, q *int) {
	tm.Expect("sat")
	tm.Assume(p != nil && q != nil)
	*p = 7
	tm.Assert(p != q)
}

func namedResult[T ~int](x T) (out T) {
	out = x
	return
}

func VerifyNamedResult(x int) {
	tm.Assert(namedResult(x) == x)
}

func VerifyNamedResultWrong(x int) {
	tm.Expect("sat")
	tm.Assert(namedResult(x) != x)
}

var lookup = map[int]int{1: 7}

func get[T ~int](x T) int { return lookup[int(x)] }

func VerifyGenericTable(x int) {
	tm.Assert(get(1) == 7)
	tm.Assert(x == 1 || get(x) == 0)
}

func VerifyGenericTableWrong(x int) {
	tm.Expect("sat")
	tm.Assert(get(x) == 0)
}

type wrapper int

func (wrapper) Unwrap() int { return 1 }

func VerifyUnrelatedUnwrap() {
	err := errors.New("x")
	var v any = wrapper(1)
	_, ok := v.(wrapper)
	tm.Assert(err != nil && ok)
}

func VerifyUnrelatedUnwrapWrong() {
	tm.Expect("sat")
	err := errors.New("x")
	var v any = err
	_, ok := v.(wrapper)
	tm.Assert(ok)
}
