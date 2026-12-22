# How-to guides

Short recipes for common tasks. Each assumes `tminus` is installed and on `PATH`. For a first walkthrough, see [Write your first Go harness](FIRST_HARNESS.md).

- [Scan a package for runtime errors](#scan-a-package-for-runtime-errors)
- [State a caller precondition for a scan](#state-a-caller-precondition-for-a-scan)
- [Check whether a counterexample is real](#check-whether-a-counterexample-is-real)
- [Detect changes to verified code](#detect-changes-to-verified-code)
- [Run proofs in CI](#run-proofs-in-ci)
- [Investigate a timeout](#investigate-a-timeout)

## Scan a package for runtime errors

1. Scan the package directory:

   ```sh
   tminus scan ./pkg
   ```

2. Read the table. A `fail` row has a counterexample, and its details show the failing check and the inputs:

   ```text
   | Share | unsat | sat | fail | 1 | 81 |

   **Share**

   failed div_zero at pkg/share.go:16:9

       input total = -9223372036854775808
       input n = 0
   ```

3. Rerun one function while you work on it:

   ```sh
   tminus scan ./pkg --only Share
   tminus scan ./pkg --only Cell.Read
   ```

4. For each `error` row, read the reason. Rows with the same reason are grouped under the first one. An unsupported input type names the parameter or field. Write a `VerifyXxx` harness that constructs the value instead.

A scan checks only exported functions and methods. Write a [harness](GO_REFERENCE.md) for unexported code or for states that need setup calls.

## State a caller precondition for a scan

A scan tries every input. If a function requires something of its callers, state it as a leading premise:

```go
import "github.com/notJoon/tminus/tm"

// Split divides total among n people. Callers must pass n > 0.
func Split(total, n int) int {
	tm.Assume(n > 0)
	return total / n
}
```

The scan then reports `unsat` for `Split`. At runtime, a call with `n <= 0` panics in `tm.Assume`. The premise can read inputs and use type conversions, but cannot call functions. See [Entry premises](GO_REFERENCE.md#entry-premises).

If you can't change the function, write a harness with the premise instead.

## Check whether a counterexample is real

A counterexample satisfies the model, which can allow values that no real caller produces. Replay it natively:

```sh
tminus scan ./pkg --playback
tminus test ./pkg --playback
```

Each `sat` row gets a playback line:

```text
playback (reproduced): div_zero at pkg/share.go:16:9 -> runtime error: integer divide by zero
```

| Status | Next step |
| --- | --- |
| `reproduced` | The Go call fails with these inputs. Fix the code or add a premise. |
| `spurious` | Go returned normally, or panicked in a different `tm.Assume`. Check the reported assumptions for a model limitation. |
| `skipped` | The detail names the value that has no Go representation. Reproduce it by hand or in a harness. |
| `error` | The generated test failed to build or run. The detail names the first failure. |
| `timeout` | The spec's budget ran out during `go test`. Rerun with a larger `--timeout`. |

Harness playback supports integers, Booleans, concrete strings, and nil pointers. Scan playback also rebuilds arrays, structs, pointers, and slices. See [Native playback](specification.md#native-playback).

## Detect changes to verified code

A proof covers the code as it was when it ran. To learn which proofs saw changed code:

1. Save a report on the current code:

   ```sh
   tminus test ./... --json before.json
   ```

2. After editing, compare against it and save the next baseline:

   ```sh
   tminus test ./... --baseline before.json --json after.json
   ```

3. Read the drift notices:

   ```text
   **VerifyClampInRange**

   covered code changed, verdict unchanged
   ```

A notice means a function, type, or setting that the proof depends on changed. Edits elsewhere in the package produce no notice. Drift never fails a run. Check whether the property still says what you meant. See [IR drift](CLI.md#ir-drift).

## Run proofs in CI

Add a step that runs every harness and spec in the module:

```sh
tminus test ./...
```

The step fails on a counterexample that a harness did not expect, a timeout, an input error, or a duplicate spec ID. Exit status `2` signals a setup problem such as an empty selection. See [Exit status](CLI.md#exit-status).

- Install Go, Z3, and tminus in the job. Go runs offline with `GOTOOLCHAIN=local`, so the job's Go must satisfy the module's `go` directive and its dependencies must already be in the module cache.
- Recursive discovery skips nested modules and `testdata`. List them as separate patterns, for example `tminus test ./... ./testdata/fixture`.
- To keep a report, add `--json report.json` and upload it as an artifact. A later job can pass it to `--baseline`.

## Investigate a timeout

1. Read the stage in the row's details:

   ```text
   solver.check: timed out within the --timeout 60s per-spec budget, which also covers discovery and lowering
   ```

2. Match the stage with the work in progress. See [Timeouts](CLI.md#timeouts).

   | Stage | Try |
   | --- | --- |
   | `lower`, `vc` | Simplify the code under test, or narrow the selection with `--only`. |
   | `encode`, `solver.check` | Lower the loop bound with `tm.LoopFuel`, add premises that bound the inputs, or split the property into smaller harnesses. |
   | `solver.witness` | Rerun with a larger `--timeout`. The query was decided but its counterexample was not yet read. |

3. To confirm a change helps, rerun the one spec with a larger budget:

   ```sh
   tminus test ./pkg --only VerifySlow --timeout 300
   ```
