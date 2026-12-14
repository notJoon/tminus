# x/tools v0.54.0 verification

Run from the tminus root. The specs read the pinned module through a link in
the ignored target directory. Create the link once.

```sh
go mod download golang.org/x/tools@v0.54.0
mkdir -p target
ln -s "$(go env GOMODCACHE)/golang.org/x/tools@v0.54.0" target/x-tools-v0.54.0
mise run verify experiments/x-tools/lcs.spec.json
```

The LCS example expects two proofs and one counterexample. All three count as
passes. To include the sparse integer set experiments, run
`mise run verify experiments/x-tools`. On Go 1.27.0 darwin/arm64, five cases
matched their expected verdicts and one timed out. The full run exits nonzero
on that timeout.

## LCS segment trimming

A segment (X, Y, Len) uses half-open intervals in both sequences. Both input
segments have positive length and start and end coordinates between 0 and 8.
A compatible nonempty subsegment exists exactly when the first point of the
candidate precedes the existing segment in both axes, or the last point
follows it in both axes. This criterion is independent of the trimming order.

Every accepted segment is contained in the candidate on the same diagonal and
lies on the reported side of the existing segment. For existing (0,5,2) and
candidate (1,3,5), overlap reports bad although (5,7,1) can be kept. With the
extra premise that the existing segment is at least as long as the candidate,
no counterexample exists within the tested bounds.

A native Go cross-check enumerated every positive-length subsegment for each
of the 41,616 ordered input pairs. It found zero invalid accepted results and
3,141 rejected pairs with a compatible subsegment. None of the latter met the
extra length premise.

The caller fix sorts the original segments by length, but an accepted segment
can shrink. Calling fix directly with [(0,0,4), (2,2,3), (4,4,2)] returned
[(0,0,4), (4,4,1)]. Appending (5,5,1) would also be valid. This demonstrates
a loss in the greedy repair heuristic on a synthetic input. Reachability from
a pair of real texts via the public diff API has not been established.

## Sparse integer sets

For every modeled 64-bit int, offsetAndBitIndex returns a multiple of 256
and an index in [0,255] whose mathematical sum recovers the input.

For block.insert the spec observes initial membership, both return values,
final membership and equality of the entire bits array after the first and
second insertion. The case with index zero and a clear first word proved.
With arbitrary initial bits and a symbolic index in [0,255], both 10-second
and 60-second limits expired. Native Go tested all 256 indices with four initial
patterns (clear, full, and both alternating patterns), checking the complete
bit array against the expected update after each insertion. All 1,024 passed.
