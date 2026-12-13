# Go math/bits.Sub32 verification benchmark

The verifier checks the Go 1.27.0 implementation in place. For all uint32 operands
`x` and `y` and both documented borrow inputs `b ∈ {0, 1}`, the exact result satisfies

```text
diff − 2³² × borrowOut = x − y − b
```

The negative control claims that `borrowOut` always equals zero. The candidate
found `Sub32(0, 2147483648, 1)`, which native Go confirmed returns
`(2147483647, 1)`. Both checks ran with safety checks enabled and no abstractions.

## Measurements

Median per-spec `elapsed_ms` from three fresh release CLI processes using the
same lowered IR, with a three-second solver limit (macOS arm64, Z3 5.1.0,
Rust 1.100.0). The baseline timed out on every run, so its completion time is unknown.

| Spec | Baseline (42189b4) | High-bit projection |
| --- | ---: | ---: |
| Exact subtraction | timeout · 3,009 ms | unsat · 12 ms |
| Borrow is always zero | timeout · 3,007 ms | sat · 2 ms |

The borrow calculation shifts a bitwise expression right by 31. Its low 31
bits cannot affect the result. The baseline converted whole words between
Int and BitVec at each bitwise operation. The new encoder computes the high
bit through same-width AND, OR, XOR and complement as Boolean operations,
testing each input word modulo its width. An unsigned shift returns 0 or 1,
and a signed arithmetic shift returns 0 or −1. Shared subexpressions reuse the
existing word binding.

Running the emitted queries directly through Z3 with the same three-second limit
also produced two baseline timeouts. The candidate queries returned unsat and
sat in 11 ms and 5 ms wall time respectively (one process per query).

Five runs per build, alternating which build ran first, gave the following
median suite wall times with a 15-second solver limit. Verdicts, assumptions,
conditional flags and obligation kinds and inclusion flags matched on all
158 specs and 482 obligations. Differences under a millisecond are sensitive
to host load.

| Suite | Specs | Baseline ms | Candidate ms |
| --- | ---: | ---: | ---: |
| callsbits | 69 | 91.6 | 92.5 |
| controlflow | 26 | 43.0 | 42.6 |
| quotient | 6 | 17.7 | 17.5 |
| structs | 40 | 54.6 | 55.2 |
| unicode/utf16 | 10 | 23.2 | 22.9 |
| time.Duration.Round | 7 | 107.1 | 107.1 |

## Reproduce

From the candidate checkout, lower the [spec](sub32.spec.json) once with Go
1.27.0. Build the verifier at each revision in a separate Cargo target
directory and pass the same IR file to each binary.

```sh
GNO_DIR="$(go env GOROOT)" go run ./cmd/tminus-lower \
  -spec experiments/sub32/sub32.spec.json > /tmp/sub32.ir.json
cargo build --locked --release --bin tminus-verify
"${CARGO_TARGET_DIR:-target}/release/tminus-verify" \
  --timeout 3 --json /tmp/sub32.report.json /tmp/sub32.ir.json
```
