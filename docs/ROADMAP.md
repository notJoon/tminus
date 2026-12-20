# Roadmap: from experiment to tool

Written 2026-12-14, revised 2026-12-20. This records why the project exists,
where it stands against those reasons, and the order of work that turns it
into something people other than its author can use. The spec-format decision
this plan depends on is analysed in [Harness specs](HARNESS_SPECS.md).

## Why the tool exists

Three motivations started the project.

1. Use an SMT solver on real code.
2. Remove the setup and output noise that comes with driving a solver by hand.
3. Stop proofs from going stale: a proof over a function is worthless the
   moment the function changes and nobody notices.

All three are met. The runner, the report format, counterexample rendering
and the [verifier criteria](VERIFIER_CRITERIA.md) cover the first two, and
the L0 criteria (never lie quietly) are tested properties rather than
intentions. Go harnesses in `*_tminus_test.go` files fail `go test` on a
rename before any verifier runs, `tminus test ./...` reruns every proof in
CI, and the IR hash reports when a proof's subject changed under an
unchanged verdict.

## Direction

The combination worth building is a verifier that can run with no spec at
all. Static analysers scale to whole programs but are imprecise and give no
witness. tminus is precise and gives a witness but only moves when handed a
spec. `tminus scan` closes that gap by turning the safety obligations
(`div_zero`, nil dereference, index bounds, shifts, loop exhaustion) into a
bounded model checker for Go panics with concrete inputs attached to every
finding. That is the only realistic route to criterion 16, the open
milestone: a defect in code nobody pointed the tool at.

Criterion 16 is a product of three factors. The scan has to reach the
function (coverage), the finding has to survive triage (precision), and the
package has to contain a defect the tool's strengths can expose (corpus).
Raising one factor while the others stay near zero produces nothing, so the
plan below alternates between them and measures each on its own.

## Where it stands

| Step | State | Evidence |
| --- | --- | --- |
| Go harness specs | Done | `tm.Assume`, `tm.Assert`, `tm.Expect`, `tm.LoopFuel`; JSON kept for packages the project does not own. [Harness specs](HARNESS_SPECS.md). |
| CI entry point and drift signal | Done | `tminus test ./...`, `--json`, `--baseline`, `ir_hash` and `ir_drift`. |
| Spec-less safety scan | Done | `tminus scan ./pkg`, per-function harnesses, initialisation assumptions reported as conditional verdicts (#61, #62), and `--playback` that rebuilds scan counterexamples, including slices, structs and pointers, as native Go calls. |
| Measurement | Done | `scripts/scan_stdlib.py` measures eleven standard-library packages in one command and records binaries, rejection reasons, timeouts and the stage each timeout was in (#63, #64). |
| Noise classification | Partial | Receivers with unexported fields are marked as unconfirmed through the public API (#64). Native playback confirms 25 of the 29 calibration findings and refutes none. Automatic classes and ranking remain. |
| Coverage | Diagnosed | The rejection histogram and the timeout stages are measured. No model extension from the list below has landed yet. |
| External corpus, upstream defect | Not started | Criterion 16 remains open. |
| Stateful sequences, relational properties | Not started | |

### Baseline

Eleven standard-library packages (`encoding/hex`, `encoding/binary`,
`unicode/utf8`, `container/list`, `math/bits`, `strconv`, `encoding/base64`,
`bytes`, `strings`, `sort`, `net/netip`), Go 1.27, five seconds per
function, measured at `2d35fa0`.

| Measure | Baseline |
| --- | ---: |
| Exported functions and methods | 445 |
| Lowered to IR | 128 (28.8%) |
| `sat` or `unsat` verdict | 108 (24.3%) |
| At least one generated obligation (`with_obligations`) | 69 |
| Obligation details reported before timeout (`with_reported_obligations`) | 53 |
| `sat` | 29 |
| Timed out at both five and ten seconds | 17 |

The 29 `sat` results, classified by hand: 22 nil receivers, 3 index
arguments outside the caller's contract (`sort.IntSlice.Less` and similar),
3 documented preconditions or panics (`bits.Rem32`, `base64.WithPadding`,
`utf8.EncodeRune`), 1 receiver state unreachable through the public API
(`bytes.Buffer.Bytes` with `off > len(buf)`). None is a defect. The standard
library has been fuzzed for years; it is the calibration set, not the hunting
ground. Success is measured on the corpus in step 3.

Rejections at baseline, largest first: a pointer field inside a struct
input (`netip.Addr.z`, 57; `*list.List`, 15; `*strings.Builder.addr`, 9);
string and byte conversion (13); function-typed inputs (11); `io.Reader` and
`io.Writer` inputs (11); package arrays of struct elements (8); slices of
non-scalar elements (6); `append` (5).

Of the 17 timeouts, 14 were inside a Z3 check when the budget ended, 2 in SMT
encoding, 1 in VC generation. `strings.Count` entered its last check 18 ms
after worker entry; `bytes.Runes` entered its at 9,885 ms. The two need
different fixes and neither is scheduled until step 3 shows the pattern on
another workload.

## Remaining work

### 1. Triage without hiding

Every finding stays in the report. The work is to label it and rank it so
the reader sees the one worth their time first.

1. Done. `tminus scan --playback` replays every scan `sat` natively, and
   `scripts/scan_stdlib.py --playback` fills `playback_confirmed`. On the
   calibration set 25 findings reproduce, 4 are skipped with a reason, and
   none is spurious. Playback leaves the verification totals unchanged. The
   skips point at follow-ups:
   - Allow playback when the only assumption is package initialization,
     since native execution runs the real initializers. This covers
     `base64.Encoding.WithPadding`, `EncodedLen` and `DecodedLen`.
   - Give a representative to a symbolic string that the failing obligation
     does not reference, as in `strings.Reader.Reset`.
   - Outside the calibration set, unconstrained slices can receive solver
     chosen sizes above the 65,536 element limit. A playback query that
     bounds input sizes would recover them.
   - Rebuild inputs that alias the backing of a package slice variable.
2. Classify automatically, on top of the replayed input: nil receiver;
   documented precondition or panic, recognised from the doc comment
   (`panics if`, `panics when`, `must be`); index argument on a
   `sort.Interface`-style method; receiver state unconfirmed through the
   public API (already marked). This fills `classification`.
3. Rank by input depth. A witness that needs only zero, nil or empty inputs
   ranks lowest; one that needs a specific nontrivial value ranks highest.

Done when the 29 standard-library findings are all replayed and all carry a
class, and the report's "needs attention" list for the calibration set is
empty without any finding having been suppressed.

### 2. Coverage from the histogram

Two goals on the calibration set, same corpus, toolchain and budget.

| Measure | Baseline | Goal |
| --- | ---: | ---: |
| Exported functions and methods with a verdict | 108 / 445 (24.3%) | At least 40% (178) |
| Functions with at least one generated obligation | 69 | About 100 |

The verdict denominator includes rejected and timed-out functions. A
decided function with zero obligations counts only toward the first goal.
Order of work, by functions unlocked per unit of effort:

1. Function-typed parameters as uninterpreted functions. Sound as an
   assumption, cheap, and the same mechanism serves interface inputs
   (`io.Reader`, `io.Writer`) when no implementor is configured: an open
   call whose result is reported as an assumption.
2. Implemented one pointer level per struct input path, including nil and
   shared object IDs. On Go 1.27.0 seven more `net/netip` functions
   reached conditional `unsat` verdicts. Another 50 reached a different rejection, and 32 still
   exceeded the depth budget, including `*list.List` and `*strings.Builder`.
3. String and byte conversion, `copy` and `append` on strings. These block
   the encoding and parsing packages the corpus favours.
4. Slices of struct elements and package arrays of struct elements.

### 3. A corpus with defects in it

Pick packages where the tool's strengths meet code that has not been fuzzed
to exhaustion: inputs that are scalars, byte slices and flat structs; a panic
or an arithmetic error that matters to a caller; binary protocol parsers,
varint and bit readers, CIDR, date and unit parsers, small encoders. Candidate
modules are ranked by the tool itself: run the scan, read the rejection
histogram, start with modules it can already read more than half of.

The deliverable is one finding with a replayed input, reported upstream and
acknowledged as a defect. That closes criterion 16.

### 4. What a fuzzer cannot do

Single-call panics on symbolic inputs are also what `go test -fuzz` finds,
and well-used modules have already had that done to them. The tool's edge is
elsewhere, and step 3 will show where the panic class runs out.

- Call sequences on one receiver: constructor, then two or three methods.
  The storage model from #61 keeps state between calls, and the receivers
  marked in #64 as unconfirmed through the public API are exactly the inputs
  this mode should construct instead of leaving symbolic.
- Relational properties inferred from names, reported as suggestions and
  confirmed by playback: `Encode`/`Decode`, `Marshal`/`Unmarshal` and
  `Parse`/`String` round trips, `Sort` then `IsSorted`, `Len` nonnegative,
  `Clone` equal to its source. This is the only route to defects that do not
  panic.
- Arithmetic edge cases that need a specific large value, which a fuzzer
  reaches by luck and a solver reaches directly.

### 5. Solver performance, when the corpus demands it

Known timeouts (#9, the `block.insert` case under `experiments/x-tools/`,
and the 17 calibration functions above) matter once scan mode emits many
obligations per package. Decide between per-obligation incremental solving,
a smaller default loop fuel and a bit-vector encoding on measurements from
the step 3 workload, not before.

## Not now

- A second language frontend (#28). The META issue #37 already sequences it
  after Go is self-serve. Splitting users across two half-usable frontends
  helps neither.
- More standard-library experiments. Add64 and Duration.Round proofs are good
  demonstrations and do not create users.
- Modular function contracts (a harness's proof becoming an assumption at
  call sites). Valuable, separate design, after the harness format exists.
- Precondition inference from call sites inside a module. Useful once
  unexported functions are scanned; exported entry points are the current
  trust boundary.

## Done when

A fresh clone can write a harness in a test file, run one command locally and
in CI, read a counterexample as Go values at a source position, and run the
scan over a package it did not write and get at least one finding that holds
up under native execution.
