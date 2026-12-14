# Go lowering coverage

The corpus consists of the production declarations in the Go standard library's
ASCII85, Base32, Base64 and hexadecimal codecs. These packages share byte-oriented
operations and vary in their reliance on streams, mutable buffers and strings.
The measurement counts each function and method, including unexported declarations
and init functions. A declaration counts as lowered when its body and reachable
dependencies pass the Go IR checker. A package load error fails the measurement.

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

This metric covers translation to checked IR. Running a spec or safety scan
also requires modelable inputs and successful VC generation and solving.

With slice length implemented, 16 of 70 bodies still lower. All 19 former
`len` rejections now reach slice indexing. This identifies the next operation
needed by the same declarations.

With reads and writes through slice views implemented, the total remains 16.
Of those 19 declarations, 12 now reach unsupported slicing and seven reach a
switch fallthrough. One other declaration already stopped at slicing.

Supporting keyed struct literals and taking their address brings the total to
25 of 70 (35.7%). All nine declarations previously blocked on the address of
a composite literal now lower.
