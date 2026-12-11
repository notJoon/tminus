package semantics

// Integer division truncates toward zero and panics on a zero divisor.
// https://go.dev/ref/spec#Integer_operators
func Quotient(d int) int {
	return 12 / d
}
