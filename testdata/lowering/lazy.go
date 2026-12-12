package lowering

import "iter"

type Store interface {
	Value() int
	Events() chan int
	Stream() iter.Seq[string]
	Nested() interface{ Visit(Visitor) }
}

type Entry int

func (v Entry) Value() int                        { return int(v) }
func (Entry) Events() chan int                    { return nil }
func (Entry) Stream() iter.Seq[string]            { return nil }
func (Entry) Nested() interface{ Visit(Visitor) } { return nil }

func Read(s Store) int { return s.Value() }

type Visitor func(int)
type Hooks struct{ Visit Visitor }

func Set(h *Hooks, v Visitor) (bool, Visitor) {
	h.Visit = v
	return h.Visit == nil, nil
}

func Invoke(h Hooks) { h.Visit(1) }

func Register(s Store) { s.Events() }

type TextStream = iter.Seq[string]
type IntStream = iter.Seq[int]

func Streams(s TextStream, n IntStream) (TextStream, IntStream) { return s, n }

type list struct {
	Values []int
	Count  int
}

func FirstValue(v list) int { return v.Values[0] }

func listPointer(v *list) *list { return v }
func ReadCount(v *list) int     { return listPointer(v).Count }
