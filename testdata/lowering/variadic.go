package lowering

import "fmt"

func Format(x int) (bool, string, string, string) {
	a := fmt.Sprint()
	b := fmt.Sprint(x)
	s := fmt.Sprintf("%v %v", x, x)
	return s == a && b == s, s, a, b
}

func collect(xs ...any) {}
func Local()            { collect(1) }
