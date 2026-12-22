# Go harness and scan reference

A **Go harness** is a `VerifyXxx` function that states a property in Go. A **safety scan** checks the exported functions of a package for runtime errors without a harness. Both use the same Go frontend and the same input model. For a walkthrough, see [Write your first Go harness](FIRST_HARNESS.md). For JSON specs, see the [spec file reference](specification.md).

## Harness files

`tminus test` selects harnesses with these rules.

| Rule | Detail |
| --- | --- |
| File | A same-package file whose name ends in `_tminus_test.go`. External test packages (`package x_test`) are not harness files. |
| Build | The Go command's active build configuration selects files, so build constraints apply. Ordinary `_test.go` files are not loaded. |
| Function | A top-level function named `Verify` followed by a suffix that does not start with a lowercase letter. `Verify` alone and methods are ignored. |
| Parameters | Every parameter must be named and not `_`. Each parameter is a [symbolic input](#symbolic-inputs). |
| Results | A harness must not return values. |
| ID | The function name is the spec ID used by `--only` and in reports. |

A directory with harness files but no `VerifyXxx` function is an error. Harnesses in one package are lowered independently, so an unsupported harness does not hide its siblings.

## The tm package

Import `github.com/notJoon/tminus/tm`. The package has four functions.

| Function | Argument | Where | Effect | Native execution |
| --- | --- | --- | --- | --- |
| `tm.Expect(verdict)` | Constant `"sat"`, `"unsat"`, or `"vacuous"` | First statement | Sets the expected verdict. The default is `unsat`. | No effect |
| `tm.LoopFuel(n)` | Constant from 0 through 2³² − 1 | First statement, or directly after `tm.Expect` | Sets the maximum iterations per loop execution in the harness and its callees. The default is 34. | No effect |
| `tm.Assume(cond)` | `bool` | Before the harness body | Restricts the symbolic inputs. | Panics when false |
| `tm.Assert(cond)` | `bool` | Anywhere in the harness body | Adds a claim that must hold on every modeled execution. | Panics when false |

Each harness needs at least one `tm.Assert`. Each function takes exactly one argument.

### Statement order

A harness body has up to four parts, in this order:

1. `tm.Expect`, optional.
2. `tm.LoopFuel`, optional.
3. Premises: `tm.Assume` calls and local definitions (`:=` or `var`) whose expressions are premise-safe.
4. The body: any other statement. `tm.Assert` can appear between steps, in branches, and in loops.

A `tm.Assume` after the first body statement is an error. `tm.Expect`, `tm.LoopFuel` and `tm.Assert` cannot be called from a helper function. A `tm.Assume` inside a helper is not a premise. As in Go, a false condition there panics, which creates a safety obligation.

### Premise-safe expressions

A premise and the local definitions before it can call only:

- the builtins `len`, `cap`, `min`, and `max`,
- type conversions,
- functions in source-loaded packages that return `bool`, take scalar parameters, and have no receiver or a scalar value receiver. Their bodies and dependencies must lower without package variables or abstract calls.

To share a premise, write a boolean helper and call `tm.Assume(valid(x))` directly in the harness.

```go
func VerifyPair(xs [2]int, limit int) {
	tm.LoopFuel(2)
	largest := max(xs[0], xs[1])
	tm.Assume(largest <= limit)
	for i := 0; i < 2; i++ {
		tm.Assert(xs[i] <= limit)
	}
}
```

### Expected verdicts

| `tm.Expect` | Passes when |
| --- | --- |
| `"unsat"` (default) | No modeled execution violates an assertion or safety check. |
| `"sat"` | A witness violates an assertion or safety check. |
| `"vacuous"` | The premises are contradictory. |

Contradictory premises fail `sat` and `unsat` harnesses. Verification errors always fail. See [Verdicts](specification.md#verdicts) for the full list.

## Symbolic inputs

Harness parameters and scan parameters are symbolic. An input type is accepted when it is one of these:

| Type | Notes |
| --- | --- |
| Integer, Boolean, string | Any value of the Go type. |
| Array or slice of a scalar element type | Slices have symbolic length and capacity and can share a backing allocation with other inputs or package storage. |
| Struct | Every field other than `_` must be an accepted type. Blank fields stay zero. |
| Pointer | May be nil or point to a symbolic pointee. A struct field can hold one pointer level to a scalar, scalar array, scalar slice, or pointer-free struct. |

A second pointer level, arrays or slices of non-scalar elements, interfaces, maps, and functions are rejected with the input name or field path. Construct such values inside a harness instead. [Value representation](specification.md#value-representation) describes aliasing, nil, and unexported fields in detail.

## What a harness can call

A harness and its callees can call:

- functions and methods of the package and of other packages in the same module, which are loaded from source,
- generic functions with concrete type arguments,
- methods on interfaces with a closed set of implementations,
- `math/bits` operations, and `errors.New` and `fmt.Errorf`, which return non-nil opaque errors.

A harness can read and write supported package variables. Private read-only maps with constant keys can be read by index. Calling a function without a modeled body is an `unsupported` error only if execution reaches it. See [Unsupported constructs](specification.md#unsupported-constructs).

## Safety scans

`tminus scan <PACKAGE>` builds one harness for each target and reports every reachable runtime safety violation.

| Aspect | Behavior |
| --- | --- |
| Targets | Exported functions, and exported methods of exported receiver types. Unexported code is not scanned. Write a harness for it. |
| IDs | `Function` or `Type.Method`. A pointer receiver uses the type name. |
| Inputs | Every named parameter, including the receiver, is a [symbolic input](#symbolic-inputs). Blank (`_`) and unnamed parameters receive zero values. |
| Receivers | A pointer receiver may be nil. Unexported receiver fields take arbitrary values. |
| Expectation | Always `unsat`. Any reachable safety violation fails the row. |
| Package state | Selected package variables must keep their initialized values. Mutable or escaping package state is rejected with a hint to write a harness. |
| Initialization | See [Go frontend](specification.md#go-frontend) for which initializers run and which are assumed to complete. |

### Entry premises

Leading `tm.Assume` calls in a scanned function restrict its inputs.

```go
// Split divides total among n people. Callers must pass n > 0.
func Split(total, n int) int {
	tm.Assume(n > 0)
	return total / n
}
```

An entry premise reads inputs only. It can use type conversions but no other calls, address-taking (`&`), or channel receives. At Go runtime a false premise panics, so the premise also documents and enforces the caller's obligation.

### Unexported state

A scan input can hold values that no caller of the public API can create. Reports flag two cases:

- A symbolic receiver with unexported fields. The JSON row sets `receiver_has_unexported_fields: true` and the Markdown report says that reachability through the public API has not been checked.
- A struct input with pointer fields whose verdict depends on unexported fields. The verdict is conditional and lists a `public_api_reachability` assumption.

To check only reachable states, construct the value through the public API in a harness.

### Report

Rows are ordered by their first counterexample: those with a nonzero input value first, then those with only zero values, then rows without a counterexample. The Markdown `obligations` column counts distinct source sites of generated safety checks. Zero means the target has no checks. A dash means the scan failed before a count was available. The JSON report lists every obligation. The summary line states how many exported functions were scanned.

Scan playback rebuilds structs, arrays, slices, and pointers. See [Native playback](specification.md#native-playback).
