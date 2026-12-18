# Go lowering coverage

The corpus consists of the production declarations in the Go standard library's
ASCII85, Base32, Base64 and hexadecimal codecs. These packages share byte-oriented
operations and vary in their reliance on streams, mutable buffers and strings.
The measurement counts each function and method, including unexported declarations
and init functions. A declaration counts as lowered when its body and reachable
dependencies pass the Go IR checker. A package load error fails the measurement.

The JSON report gives two counts for each package and for the whole run.
`lowered` allows external calls and open interface calls. `harness_lowered`
checks each production declaration as a callee of a same-package Go harness.
It loads same-module dependencies from source and requires modeled call targets
throughout the reachable code. Both counts measure checked IR. Neither checks
whether a particular harness can construct the inputs or prove a property.
`harness_lowered` excludes functions with unsupported call sites, even when a harness can prove the sites unreachable.
The rejection list and reason histogram describe the `lowered` count.
See [Unsupported constructs](specification.md#unsupported-constructs) for current frontend diagnostics.

Run from the repository root with the Go toolchain selected on PATH.

```sh
src="$(go env GOROOT)/src/encoding"
go run ./cmd/tminus-lower -coverage "$src/ascii85" "$src/base32" "$src/base64" "$src/hex"
```

## Initial measurement

Go 1.27.0, darwin/arm64, default build tags. The JSON output includes every
rejection with its source location. Only the first blocker is counted for each
root, so a change can reveal a second blocker in the same function.

| Package | Lowered | Functions |
| --- | ---: | ---: |
| encoding/ascii85 | 1 | 9 |
| encoding/base32 | 4 | 21 |
| encoding/base64 | 7 | 22 |
| encoding/hex | 4 | 18 |
| **Total** | **16** | **70** |

Of the 54 rejections, 19 reached an unsupported call target. The five distinct
call sites all used `len` on a slice. String indexing accounted for 10 more,
taking the address of a composite literal for 9, range statements for 5, string
length for 4, string conversion and concatenation for 3 each, and slicing for 1.
Slice length is the first implementation target because existing slice views
already carry their length.
Unsupported builtins now report `unsupported builtin <name>`, so their reason histogram keys differ from the historical `unsupported call target`.

With slice length implemented, 16 of 70 bodies still lower. All 19 former
`len` rejections now reach slice indexing. This identifies the next operation
needed by the same declarations.

With reads and writes through slice views implemented, the total remains 16.
Of those 19 declarations, 12 now reach unsupported slicing and seven reach a
switch fallthrough. One other declaration already stopped at slicing.

Supporting keyed struct literals and taking their address brings the total to
25 of 70 (35.7%). All nine declarations previously blocked on the address of
a composite literal now lower.

## Safety scan timing

A separate local measurement uses repository fixtures with modeled inputs and
known safety outcomes. Build the release runner and the Go lowerer, then run
each command three times. The JSON report is written even when findings or
unsupported functions give the scan a nonzero exit status.

```sh
cargo build --release --locked --bin tminus
go build -o target/tminus-lower ./cmd/tminus-lower
export TMINUS_LOWER="$PWD/target/tminus-lower"
for pkg in structs callsbits safety; do
  for run in 1 2 3; do
    time target/release/tminus scan --timeout 5 --json "/tmp/$pkg-$run.json" "testdata/$pkg"
  done
done
```

| Package | Median wall time | Reported obligations | SAT | UNSAT | Errors |
| --- | ---: | ---: | ---: | ---: | ---: |
| structs | 50 ms | 20 | 5 | 11 | 5 |
| callsbits | 18 ms | 4 | 0 | 6 | 1 |
| safety | 91 ms | 8 | 4 | 1 | 3 |

On darwin/arm64 with a warm Go build cache, all three runs completed without a
solver timeout. The highest reported time for an individual function was 34 ms.
The nine error rows include the intentionally rejected `ImpurePremise` fixture,
added after the timing runs. Error rows are excluded from the SAT and UNSAT counts. These small
fixtures give no performance reason to change the solver encoding. The known
`block.insert` timeout remains outside this measurement.
