# tminus

A state that can exist but can never be reached.

tminus is an SMT-based verification tool. It checks whether a sequence of function call can violate a specified property.


## Install

Requires Go 1.27, Rust 1.100, and the Z3 library. For a custom Z3 install, set `LIBRARY_PATH` to the directory containing `libz3`.

```sh
mise run install
```

Add Cargo’s bin directory (normally `~/.cargo/bin`) to your PATH. Go imports use the active toolchain with `GOTOOLCHAIN=local`. See [Package loading](docs/specification.md#package-loading) for details.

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

Start with [your first spec](experiments/net-http/README.md). [How tminus works](docs/HOW_IT_WORKS.md) explains what a verdict covers. See the [spec reference](docs/specification.md) for the format and supported semantics.




