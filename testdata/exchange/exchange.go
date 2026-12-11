package semantics

// Assignments: simultaneous writes exchange the two scalar values.
// https://go.dev/ref/spec#Assignments
func Exchange() int {
	a, b := 2, 9
	a, b = b, a
	return a - b
}
