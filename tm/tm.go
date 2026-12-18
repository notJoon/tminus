// Package tm provides the verification primitives for Go harnesses.
package tm

// Expect sets the verification result a Go harness expects ("sat", "unsat" or "vacuous").
// Call it first with a string constant. It has no effect during native execution.
func Expect(verdict string) {}

// LoopFuel sets the unrolling bound for every loop in a harness and its callees.
// Call it once before premises or statements. It has no effect at runtime.
func LoopFuel(iterations int) {}

// Assume restricts symbolic inputs when called directly in a harness.
// A false condition in a helper or at runtime panics.
func Assume(condition bool) {
	if !condition {
		panic("tm.Assume: premise is false")
	}
}

// Assert requires the condition to hold on every modeled execution.
func Assert(condition bool) {
	if !condition {
		panic("tm.Assert: claim is false")
	}
}
