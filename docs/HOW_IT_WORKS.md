# How tminus works

For each spec, tminus asks one question:

**Can an execution start in an allowed state, follow the specified steps, and violate a check?**

## Which executions count?

Declared inputs are symbolic. An `int` named `d`, for example, can take any value representable by Go's `int` on the target architecture. A precondition such as `(= pre_d 3)` restricts verification to executions where `d` starts at 3.

tminus translates the Go code and the spec's steps into constraints that describe how values and state change during execution. State carries across steps: a later step sees the changes made by earlier steps.

The solver then looks for an execution that satisfies the preconditions but violates a postcondition or a runtime safety check.

> The conceptual verification model of tminus.

```mermaid
flowchart TD
    A[Symbolic inputs] --> B[Apply preconditions]
    B --> C{Any allowed starting state?}
    C -->|No| D[vacuous]
    C -->|Yes| E[Model execution]
    E --> F{Can any execution violate a check?}
    F -->|No| G[unsat]
    F -->|Yes| H[sat]
```

## What counts as a counterexample?

Consider a simple function:

```go
func Quotient(d int) int {
    return 12 / d
}
```

Three cases from the [Quotient spec](../testdata/quotient/quotient.spec.json) illustrate what the solver can find.

| Precondition | Postcondition | Verdict | Reason |
| --- | --- | --- | --- |
| `d = 3` | `r = 4` | `unsat` | No allowed execution violates the postcondition. |
| `d = 3` | `r = 5` | `sat` | The function returns 4, not 5. |
| `d = 0` | `true` | `sat` | Division by zero violates a runtime safety check. |

A `sat` verdict comes with a counterexample that identifies the failing check and the values that cause it.

A failed postcondition points to a claim in the spec. A failed safety check, such as `div_zero`, points to an operation in the Go code. Safety checks are enabled by default, even when the postcondition is `true`.

`bits_carry` means the carry input to `bits.Add64` or the borrow input to `bits.Sub64` is neither 0 nor 1. Go leaves the results undefined and continues without panicking. tminus continues checking with an arbitrary uint64 word and an independent carry or borrow of 0 or 1. Playback prefers a replayable witness and skips this one when none is available.

The `expect` field controls whether a verdict counts as a passing test. It does not change what the solver checks.

## How far does a verdict reach?

An `unsat` verdict means that every modeled execution satisfying the preconditions satisfies all included checks.

If no starting state satisfies the preconditions, tminus reports `vacuous` instead. For example, requiring `d` to be both 3 and 0 leaves nothing to verify.

Verification can also depend on assumptions about code outside the model. If an imported function is modeled by a contract stating that it returns its argument, the proof depends on that contract being correct. A counterexample may likewise contain values allowed by the model but impossible in the actual implementation.

tminus reports these assumptions alongside the verdict. See [Call boundaries](specification.md#call-boundaries) for details.
