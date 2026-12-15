// Package tm provides the verification primitives for Go harnesses.
package tm

// Expect sets the verification result a Go harness expects ("sat" or "unsat").
// Call it first with a string constant. It has no effect during native execution.
func Expect(verdict string) {}

// Assume restricts symbolic inputs. A concrete call panics if the premise fails.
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
