# tminus

A state that can exist but can never be reached.

tminus is an SMT-based verification tool. It checks whether a sequence of function call can violate a specified property.


## Install

Requires Go 1.27, Rust 1.100, and the Z3 library.

```sh
go install ./cmd/tminus-lower
cargo install --path crates/runner
```


## Usage

```text
tminus [--only <ID>] [--timeout <SECS>] [--out <FILE.md>] [--json <FILE>] <PATH>...
```

* `PATH` accepts spec files, directories searched recursively for specs, or lowered JSON programs.
* `--only <ID>` verifies one spec by ID.
* `--timeout <SECS>` sets the per-spec Z3 timeout (default 60).
* `--out <FILE.md>` saves the Markdown printed to stdout.
* `--json <FILE>` saves the JSON report.


## Features

* Verify postcondition and runtime safety under specified preconditions.
* Explore symbolic inputs and inspect counterexamples.
* Observes state changes across multiple calls.
* Model external calls and interface dispatch with explicit assumptions


## Specification

Verifications specs are written in JSON with SMT-LIB predicates.

See [spec](specification.md) documentation for the format and supported semantics.




