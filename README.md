# tminus

A state that can exist but can never be reached.

tminus is an SMT-based verification tool. It checks whether a sequence of function call can violate a specified property.

> [!WARNING]
> Formal proofs can provide stronger guarantees than testing, given the same specification and assumptions. However, proving correctness against a specification does not establish the correctness of the specification itself.
>
> Formalization and verification can reveal contradictions and unintended consequences, but they cannot, by themselves, establish that the specification accurately captures real-world requirements.


## Install

Requires Go 1.27, Rust 1.100, and the Z3 library. For a custom Z3 install, set `LIBRARY_PATH` to the directory containing `libz3`.

```sh
mise run install
```

Add Cargo’s bin directory (normally `~/.cargo/bin`) to your PATH. Go imports use the active toolchain with `GOTOOLCHAIN=local`. If you set `GOROOT`, it must match the `go` binary on `PATH`. See [Package loading](docs/specification.md#package-loading) for details.

For a coverage baseline on the 11 standard-library calibration packages, run `python3 scripts/scan_stdlib.py > coverage.json` with the installed binaries on PATH. Use `--timeout 10` for a ten-second per-function budget. Set `TMINUS` and `TMINUS_LOWER` to the binaries from the intended build, especially when using `CARGO_TARGET_DIR`. The JSON records their paths and hashes, the runner version, available revision metadata, and timed-out function names. The `timeout_stages` map records the last stage reached by each timed-out function. Worker stages distinguish solver setup (`solver.prepare`), the satisfiability check (`solver.check`), and model retrieval and decoding (`solver.witness`). A plain `solver` covers driver work or a solver-returned timeout without a worker marker. For hard worker timeouts, `timeout_stage_started_ms` gives the elapsed time since worker entry when its last stage began. Discovery, lowering and worker launch are outside that clock. A `verify` entry means the worker deadline expired before its first stage marker arrived. The `coverage_goals` object tracks the two roadmap milestones independently: decided verdicts for at least 40% of exported functions and at least 100 functions with a reported safety obligation. Playback and classification are unmeasured.

## Usage

```text
tminus [OPTIONS] <PATH>...               # verify JSON specs
tminus test [OPTIONS] [PATTERN]...       # verify Go harnesses and JSON specs (default ./...)
tminus scan [OPTIONS] <PACKAGE_DIR>      # check runtime safety of exported functions
```

`scan` takes one package directory, not a `./...` pattern or a `.go` file.
`--playback` applies only to Go harnesses verified with `tminus test`.

* `PATH` accepts spec files or directories searched recursively for specs.
* `--only <ID>` verifies one spec by ID. For `scan`, use `Function` or `Type.Method`.
* `--timeout <SECS>` sets a per-spec wall-clock budget (default 60). Discovery and lowering time count against each spec that shares them. The remaining budget covers VC generation, SMT encoding, solving, and optional playback. A timeout before spec IDs are available is reported against the input path.
* `--out <FILE.md>` saves the Markdown printed to stdout.
* `--json <FILE>` saves the JSON report, including an `ir_hash` for each lowered spec.
* `--baseline <FILE>` compares matching spec IDs against a previous JSON report.
* `--playback` replays sat Go-harness counterexamples natively with `go test`.
* `--raw-model` prints raw solver values in counterexamples.

Exit status is `0` when all results match expectations, `1` for verification failures or individual input errors recorded in the report, and `2` for usage errors (including an invalid `scan` path), an empty selection, an unmatched `--only` ID, or a report file write failure.

```sh
tminus test ./testdata/structs --json before.json
# After editing the package, compare against the saved run.
tminus test ./testdata/structs --baseline before.json --json after.json
```

The SHA-256 digest covers the harness, reachable lowered functions and types,
and verification settings such as safety checks and loop bounds. Source positions,
expected verdicts and timings are excluded. A changed digest produces a Markdown
notice and an `ir_drift` entry with the previous hash and verdict. Drift is
informational. The verification result determines success. A new spec or an older
report without a hash establishes a first measurement when the new report is saved.


## CI verification

Run `tminus test ./...` to verify active same-package Go harnesses and
`*.spec.json` files under the current directory, including specs in folders
without Go files. Pass one or more directories or recursive patterns, for example
`tminus test ./internal/frontend ./internal/lower`. Overlapping patterns run each
discovered package or spec file once, in order of first discovery. Recursive
discovery skips nested modules, vendor, testdata, directories starting with a
dot or underscore, and caches marked by `CACHEDIR.TAG` (or `.rustc_info.json`
in a Cargo `target` directory). You can select any of those directories explicitly.
The command fails on an empty selection, duplicate spec IDs, input errors, or
an unexpected verdict. Report and baseline flags work as in a single run.

CI runs `tminus test` in each directory with tracked repository proof files,
including nested modules such as `testdata/boundaries`. The default suite
excludes the external-source suites under `experiments` and `testdata/uint256`.
The runner integration test checks the intentionally failing quotient diagnostics
separately. To run the CI proof step locally from the repository root:

```sh
go build -o target/tminus-lower ./cmd/tminus-lower
cargo build --locked --bin tminus --target-dir target
TMINUS_LOWER="$PWD/target/tminus-lower" python3 scripts/verify_owned.py
```

## Safety scan

Run `tminus scan ./pkg` to check exported functions and exported methods of
exported receiver types with symbolic arguments. For example,
`tminus scan ./testdata/quotient`
reports division by zero at the division expression with `input d = 0`.
Use `--only Function` or `--only Type.Method` to select one entry point.
The usual timeout, JSON report and baseline options also apply.

Each function gets its own safety harness. The solver searches for a witness
for each reachable safety obligation within the function's timeout. The report
places nonzero examples first and includes unsupported functions. The Markdown
`obligations` column counts distinct source sites of generated safety checks; the JSON
report lists every obligation. A zero means no checks were generated. A dash means the scan failed before a count was available. Findings,
incomplete checks and unsupported functions produce a nonzero exit status.

Inputs can be modeled integers, booleans, strings, scalar arrays, structs made
of these types, and pointers to these values. Pointers can be nil or share a
modeled object. Multiple pointer inputs must point to the same scalar type.
Blank (`_`) and unnamed parameters receive zero values and generate no symbolic
inputs. Slices of scalar elements can share overlapping windows, including with
package arrays and slices. Scans reject mutable package state and storage
overlaps the executor cannot represent. Interface and nested pointer inputs
produce a diagnostic.

Method scans allow nil pointer receivers. Struct inputs can include arbitrary values for unexported fields. For a symbolic receiver with such fields, the JSON row carries `receiver_has_unexported_fields: true` and the Markdown report flags public-API reachability as unchecked. A witness in this model may violate a receiver invariant or a documented caller precondition. To check states reachable through a public API, construct the receiver and make the calls in a Go harness.

A leading `tm.Assume(d != 0)` in the target function restricts its
scan inputs. Entry premises accept expressions over inputs without function
calls or address-taking. At ordinary Go runtime a false premise panics.

## Features

* Verify postcondition and runtime safety under specified preconditions.
* Explore symbolic inputs and inspect counterexamples.
* Observes state changes across multiple calls.
* Model external calls and interface dispatch with explicit assumptions


## Specification

In a same-package `*_tminus_test.go` file, write a `VerifyXxx` function with named
inputs. The input types follow the same rules as [safety scans](#safety-scan),
including structs, scalar arrays and nullable pointers. Go's build constraints apply.
For example,
[the Quotient harnesses](testdata/quotient/quotient_tminus_test.go) include this proof.

```go
func VerifyQuotient(d int) {
    tm.Assume(d == 3)
    r := Quotient(d)
    tm.Assert(r == 4)
}
```

Import `github.com/notJoon/tminus/tm`. Put `tm.Assume` calls at the start of the
harness. You can introduce local variables with pure expressions before a premise.
Premises support `len`, integer `min` and `max`, and boolean predicates with scalar
parameters and scalar value receivers. A false `tm.Assume` inside a helper panics
and creates a safety obligation. To share a premise, write a boolean helper and
call `tm.Assume(valid(x))` directly in the harness.

Use `tm.Assert` between steps, in branches or in loops. Set the per-loop bound
with `tm.LoopFuel(n)` before the first premise or statement, after `tm.Expect`
if present. The bound defaults to 34 and applies to callees as well. Reaching the
bound with another iteration pending creates a loop exhaustion obligation.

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

Harnesses can call modeled functions from other packages in the same module,
generic helpers with concrete type arguments and closed interface methods.
`errors.New` and `fmt.Errorf` produce non-nil errors. Arguments are evaluated,
and formatting that might invoke user methods is rejected. Error messages and
unwrapping are outside this model. Private package maps with constant keys and
scalar or flat struct literals can be read if every use is an index read.

Run the package tests to type-check the harness, and tminus to verify it.

```sh
go test ./testdata/quotient
tminus test ./testdata/quotient --only VerifyQuotient
```

Omit `--only` to run the harnesses and JSON specs in that directory. Go harnesses default to `unsat`: a counterexample fails the check.
To test that a counterexample exists, put `tm.Expect("sat")` first in the harness,
before any premises. A witness for a failed assertion or safety check then counts
as a pass, and `unsat` fails. You can also write `tm.Expect("unsat")` explicitly.
Contradictory premises fail these checks. Use `tm.Expect("vacuous")` to check
that the premises themselves are inconsistent. Verification errors always fail.
The `--playback` option replays concrete scalar inputs and nil pointers. Reports
mark unsupported inputs, including structs, arrays and non-nil pointers, as skipped.
A skipped replay leaves the verdict check unchanged. A spurious witness, replay
error or timeout fails the run even for an expected SAT result. The generated
test and overlay live in the system temporary directory.

JSON specs support external targets, SMT-LIB predicates and explicit call contracts.

Start with [your first spec](experiments/net-http/README.md). [How tminus works](docs/HOW_IT_WORKS.md) explains what a verdict covers. See the [spec reference](docs/specification.md) for the format and supported semantics.




