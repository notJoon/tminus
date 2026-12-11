package controlflow

func Abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

func Chain(x int) int {
	if x := x + 1; x < 1 {
		return 1
	} else if x == 2 {
		return x + 3
	}
	return x
}

type counter struct{ calls int }

func (c *counter) advance() bool {
	c.calls++
	return true
}

func SwitchOrder(target int) int {
	var c counter
	switch {
	case c.advance() && c.calls == target, c.advance() && c.calls == target:
		return c.calls
	default:
		return 10 + c.calls
	case c.advance() && c.calls == target:
		return c.calls
	}
}

func Tagless(x int) int {
	switch {
	default:
		return 9
	case x == 0, 12/x > 2:
		return 4
	}
}

func Skip(x int) int {
	n := 1
	if x == 0 {
		goto end
	}
	n = 3
end:
	return n
}

func Local(x int) int {
	var a, b int
	var c, d = x, 2
	a += c
	a *= d
	a--
	b++
	a -= b
	a /= 2
	return a
}

func Short(d int) int {
	if d != 0 && 12/d > 2 {
		return 1
	}
	return 0
}

func Either(d int) int {
	if d == 0 || 12/d > 2 {
		return 1
	}
	return 0
}

func Eager(d int) int {
	q := 12 / d
	if d != 0 && q > 2 {
		return 1
	}
	return 0
}

func Branch(d int) int {
	r := 4
	if d <= 0 {
		r = 12 / d
	}
	return r + 1
}

type Cell [1]int

func Write(x int, a, b *Cell) int {
	a[0] = 1
	b[0] = 2
	p := a
	if x > 0 {
		p = b
		a[0] = 3
	} else {
		b[0] = 4
	}
	p[0]++
	return 10*a[0] + b[0]
}
