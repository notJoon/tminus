# tminus

A state that can exist but can never be reached.

tminus uses an SMT solver to check properties of Go code. Write a Go harness to verify a property across one or more calls, or scan a package for runtime errors such as division by zero. A counterexample shows which inputs violate a property under the modeled assumptions and bounds.

## Install

From the repository root, install with [mise](https://mise.jdx.dev/). The build requires Go 1.27, Rust 1.100, and the Z3 library.

```sh
mise run install
```

Add Cargo’s bin directory (normally `~/.cargo/bin`) to your `PATH`. If you set `GOROOT`, it must match the `go` binary on `PATH`.

## Verify a property

A same-package `*_tminus_test.go` file can define a `VerifyXxx` function with symbolic inputs. This example checks that `Quotient`, which computes `12 / d`, returns 4 when `d` is 3.

```go
package semantics

import proof "github.com/notJoon/tminus/tm"

func VerifyQuotient(d int) {
    proof.Assume(d == 3)
    r := Quotient(d)
    proof.Assert(r == 4)
}
```

Run the example from the repository root. A passing proof reports `unsat`, meaning the solver found no input that satisfies the premise and violates the assertion.

```sh
tminus test ./testdata/quotient --only VerifyQuotient
```

## Safety scan

Scan a package directory to check its exported functions and methods with symbolic inputs. Scanning the same example finds the zero divisor because the scan allows `d = 0`.

```sh
tminus scan ./testdata/quotient --only Quotient
```

Add `--playback` to run each counterexample natively with `go test` and report whether it reproduces.

## Documentation

Tutorials:

- [Write your first Go harness](docs/FIRST_HARNESS.md)
- [Write your first JSON spec](experiments/net-http/README.md)

How-to guides:

- [Scan a package, replay counterexamples, track drift, run in CI](docs/HOW_TO.md)

Reference:

- [Command-line reference](docs/CLI.md)
- [Go harness and scan reference](docs/GO_REFERENCE.md)
- [Spec format, verdicts and supported Go semantics](docs/specification.md)

Explanation:

- [How tminus works](docs/HOW_IT_WORKS.md)

Run `tminus --help` for commands and options.
