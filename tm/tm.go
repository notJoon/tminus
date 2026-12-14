// Package tm provides the verification primitives for Go harnesses.
package tm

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
