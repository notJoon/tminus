# Go math/bits.Add64 and ReverseBytes16

The [suite](bits.spec.json) checks the Go 1.27.0 implementations in place. For
all uint64 operands and carry inputs 0 or 1, the returned sum and carry must
reconstruct the mathematical sum. For every uint16 input, the byte reversal
must equal `256 * (x mod 256) + floor(x / 256)`.

## Release CLI measurements

Both builds used the same lowered IR, a three-second solver limit, and Z3
5.1.0 on macOS arm64. Each entry is the median per-spec `elapsed_ms` from
three fresh CLI processes. A timeout gives a lower bound on completion time.

| Claim | Baseline (48e2e42) | Candidate |
| --- | ---: | ---: |
| Exact Add64 sum and carry | timeout · 3,015 ms | unsat · 7 ms |
| Carry always equals zero | timeout · 3,021 ms | sat · 1 ms |
| Exact ReverseBytes16 byte order | timeout · 3,006 ms | unsat · 1 ms |
| Reversal always preserves the input | sat · 130 ms | sat · <1 ms |

Add64 reads the top bit of a bit-clear expression. The encoder now computes
that bit as the left operand's top bit AND the negation of the right operand's
top bit. ReverseBytes16 combines `x >> 8` and `x << 8`. For two unsigned
shifts of the same width, the encoder can add their results when the right
shift leaves at most as many significant bits as the left shift clears.
Overlapping shifts and sign-extending right shifts retain their bitwise OR.

All four checks included safety obligations where applicable and reported no
assumptions. Native Go reproduced both counterexamples. Adding 2⁶³, 2⁶³−1 and
carry-in 1 gives sum 0 and carry-out 1. Reversing 0x00ff gives 0xff00.
The native byte-reversal result also matched the arithmetic specification for
all 65,536 inputs.

## Regression comparison

Five runs per build, alternating execution order, preserved verdicts, reported
assumptions, conditional flags and obligation kinds and inclusion flags for
160 existing specs and 484 obligations. Median suite wall times include
process startup and report I/O.

| Suite | Baseline ms | Candidate ms |
| --- | ---: | ---: |
| callsbits | 94.6 | 97.1 |
| controlflow | 51.8 | 50.4 |
| quotient | 19.8 | 18.8 |
| structs | 55.2 | 57.6 |
| math/bits.Sub32 | 10.2 | 10.1 |
| unicode/utf16 | 27.5 | 27.2 |
| time.Duration.Round | 108.8 | 107.7 |

## Reproduce

Lower once with Go 1.27.0 from the candidate checkout. Build the release CLI
at each revision in separate Cargo target directories and use the same IR.

```sh
GNO_DIR="$(go env GOROOT)" go run ./cmd/tminus-lower \
  -spec experiments/bits-add-reverse/bits.spec.json > /tmp/bits-add-reverse.ir.json
cargo build --locked --release --bin tminus-verify
"${CARGO_TARGET_DIR:-target}/release/tminus-verify" \
  --timeout 3 --json /tmp/bits-add-reverse.report.json /tmp/bits-add-reverse.ir.json
```
