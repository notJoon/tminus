# Write your first Go harness

In this tutorial, you'll write a Go harness, prove a property for every input, read a counterexample, and replay it with `go test`.

You'll verify a `Clamp` function that limits a value to a range. A harness is an ordinary Go function, so you write the property in Go instead of a JSON spec.

## Prerequisites

Install `tminus` from the repository root as described in the [README](https://github.com/notJoon/tminus/blob/main/README.md#install). Run every command in this tutorial from the repository root, so the harness can import `github.com/notJoon/tminus/tm`.

This tutorial was tested with Go 1.27.3 and Z3 5.1.0.

## 1. Write the code under test

Create a directory named `scratch/clamp` and add `clamp.go`:

```go
package clamp

// Clamp limits x to the range [lo, hi].
func Clamp(x, lo, hi int) int {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}
```

## 2. Write a harness

Add `clamp_tminus_test.go` to the same directory:

```go
package clamp

import "github.com/notJoon/tminus/tm"

func VerifyClampInRange(x, lo, hi int) {
	tm.Assume(lo <= hi)
	r := Clamp(x, lo, hi)
	tm.Assert(lo <= r && r <= hi)
}
```

The harness has three parts:

- The parameters `x`, `lo`, and `hi` are symbolic inputs. They can take any `int` value.
- `tm.Assume` restricts the inputs to ranges where `lo` does not exceed `hi`.
- `tm.Assert` states the property: the result lies inside the range.

The file name must end in `_tminus_test.go` and the function name must start with `Verify`. `go test` compiles the file but does not run the harness.

## 3. Run the harness

Type-check the harness, then verify it:

```sh
go test ./scratch/clamp
tminus test ./scratch/clamp
```

You should see output similar to the following (elapsed times may vary):

```text
| spec | expect | verdict | result | ms |
| --- | --- | --- | --- | ---: |
| VerifyClampInRange | unsat | unsat | pass | 224 |

1 pass, 0 fail, 0 timeout, 0 error
```

`unsat` means the solver found no input that satisfies the premise and violates the assertion. The property holds for every `int` triple with `lo <= hi`.

## 4. Find a counterexample

Delete the `tm.Assume(lo <= hi)` line and run the harness again:

```sh
tminus test ./scratch/clamp
```

```text
| spec | expect | verdict | result | ms |
| --- | --- | --- | --- | ---: |
| VerifyClampInRange | unsat | sat | fail | 110 |

**VerifyClampInRange**

failed assertion at scratch/clamp/clamp_tminus_test.go:7:12

    input x = -1
    input lo = 0
    input hi = -1
    r = 0

0 pass, 1 fail, 0 timeout, 0 error
```

Without the premise, the solver finds a range where `lo` exceeds `hi`. `Clamp` returns `lo`, which is greater than `hi`, so the assertion fails. The report lists the inputs in parameter order and the local `r` at the failure.

## 5. Replay the counterexample

Check that the counterexample is real by running it natively:

```sh
tminus test ./scratch/clamp --playback
```

The report gains one line:

```text
playback (reproduced): VerifyClampInRange(-1, 0, -1) -> tm.Assert: claim is false
```

`reproduced` means `go test` called the harness with these values and the assertion panicked. The counterexample is not an artifact of the model.

## 6. Keep the counterexample as a test

A counterexample can document behavior you want to keep. Rename the harness and add `tm.Expect("sat")` as its first statement:

```go
func VerifyClampNeedsOrderedBounds(x, lo, hi int) {
	tm.Expect("sat")
	r := Clamp(x, lo, hi)
	tm.Assert(lo <= r && r <= hi)
}
```

Restore `VerifyClampInRange` from step 2 in the same file and run both:

```sh
tminus test ./scratch/clamp
```

```text
| spec | expect | verdict | result | ms |
| --- | --- | --- | --- | ---: |
| VerifyClampInRange | unsat | unsat | pass | 70 |
| VerifyClampNeedsOrderedBounds | sat | sat | pass | 28 |
```

Both rows pass because each verdict matches its expectation. The second row still prints its counterexample.

When you're done, delete `scratch/clamp`.

## Next steps

- [Scan a package for runtime errors](HOW_TO.md#scan-a-package-for-runtime-errors) without writing a harness.
- [Go harness and scan reference](GO_REFERENCE.md) lists the rules for premises, inputs, and loop bounds.
- [How tminus works](HOW_IT_WORKS.md) explains what a verdict covers.
