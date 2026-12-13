# Integer encoding benchmark

The ten-spec UTF-16 suite checks Go’s unmodified `unicode/utf16` scalar functions.
Both valid-pair contracts timed out on main at `62f5510`. Each has one
postcondition obligation. With a separate 30-second limit the baseline also timed
out on both contracts. All four deliberately wrong controls returned `sat` on
both builds.

| Contract | Main verdict | Candidate verdict | Main ms | Candidate ms | Main SMT bytes | Candidate SMT bytes |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| EncodeRune_pair | timeout | unsat | 3007 | 4 | 1989 | 1505 |
| DecodeRune_pair | timeout | unsat | 3007 | 2 | 2013 | 1963 |

Per-contract time is the production CLI’s `elapsed_ms`, including VC generation,
encoding, solver work and verdict handling. SMT bytes count the serialized
`set-logic`, body and goal passed to Z3 before checking. Timeout observations give
a lower bound on proof time. A separate run with the shift and mask changes
alone proved EncodeRune_pair in 6 ms and timed out on DecodeRune_pair at 3 s.

| Suite | Specs | Obligations | Main wall ms | Candidate wall ms |
| --- | ---: | ---: | ---: | ---: |
| utf16 | 10 | 10 | 6040 | 27 |
| quotient | 6 | 12 | 22 | 21 |
| callsbits | 69 | 274 | 116 | 100 |
| controlflow | 26 | 76 | 53 | 48 |
| structs | 40 | 96 | 70 | 62 |

The four repository suites kept their verdicts, conditional flags, reported
assumptions and obligation kinds and inclusion flags across all runs. Suite wall
times include process startup, reading IR and writing the JSON report. Both
tables show medians from three fresh release CLI processes per suite per build
on macOS 26.6.2 arm64, Rust 1.100.0 and Z3 5.1.0. Short suite timings are
sensitive to host load.

## Reproduction

Build `cargo build --release --locked --bin tminus-verify` in the baseline
and candidate worktrees with separate `CARGO_TARGET_DIR` values. Generate the
UTF-16 input once with Go 1.27.0, then give those same IR bytes to both binaries.

```sh
GNO_DIR="$(go env GOROOT)" go run ./cmd/tminus-lower -spec experiments/utf16/scalars.spec.json > /tmp/utf16.ir.json
"$CARGO_TARGET_DIR/release/tminus-verify" --timeout 3 --json /tmp/utf16.report.json /tmp/utf16.ir.json
```

The spec is `experiments/utf16/scalars.spec.json` in this repository. The IR SHA-256
was `e1cb2c93ed2e04d01acd07a59dfa4bda676a2d0ca6fe785975b80523659fb777`.
The baseline CLI exits 1 when the expected `unsat` times out. For each repository
suite, lower `testdata/<suite>/<suite>.spec.json` and run both binaries with
`--timeout 15`. The timeout applies per solver check.
