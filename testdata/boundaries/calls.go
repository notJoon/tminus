package boundaries

import "example.org/dep"

func External(x int) int { return dep.Identity(x) }

func Hidden(x int) int  { defer func() {}(); return x }
func Wrapper(x int) int { return Hidden(x) }

func CountDown(n int) int {
	if n == 0 {
		return 3
	}
	return CountDown(n - 1)
}

type Record struct {
	Other chan string
	Value int
}

func (r Record) Read() int { return r.Value }
func (r Record) Unused()   { close(r.Other) }

func Stop() { panic("stop") }

func Sometimes(x bool) int {
	if x {
		return Hidden(1)
	}
	return 0
}

func Concrete(x int) int { return x + 1 }

func Mutate(p *Record) { p.Value++ }

func Even(n int) bool {
	if n == 0 {
		return true
	}
	return Odd(n - 1)
}

func Odd(n int) bool {
	if n == 0 {
		return false
	}
	return Even(n - 1)
}

type Reader = dep.Reader

func ReadValue(r Reader) int { return r.ReadValue() }

type Cell struct{ Value int }

func (p *Cell) Read() int { return p.Value }
func Change(p *Cell)      { p.Value++ }
