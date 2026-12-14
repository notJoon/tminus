# Roadmap: from experiment to tool

Written 2026-12-14. This records why the project exists, where it stands
against those reasons, and the order of work that turns it into something
people other than its author can use. The spec-format decision this plan
depends on is analysed in [Harness specs](HARNESS_SPECS.md).

## Why the tool exists

Three motivations started the project.

1. Use an SMT solver on real code.
2. Remove the setup and output noise that comes with driving a solver by hand.
3. Stop proofs from going stale: a proof over a function is worthless the
   moment the function changes and nobody notices.

The first two are met. The runner, the report format, counterexample
rendering and the [verifier criteria](VERIFIER_CRITERIA.md) cover them, and
the L0 criteria (never lie quietly) are tested properties rather than
intentions.

The third is not met. The tool verifies the original package in place, so a
rerun always reflects current code, but nothing triggers that rerun. Specs
live in JSON files beside the code. Renaming a function breaks the spec, and
the break is only visible to someone who runs tminus.

## What blocks real use

In order of cost to a new user.

| Blocker | Evidence |
| --- | --- |
| Authoring cost. Predicates are raw SMT-LIB inside JSON strings with memorised symbol conventions (`pre_d`, `post_r`, `saved_i.X`). | Every spec under `experiments/` and `testdata/`. Tracked as #31. |
| Narrow Go coverage. Maps, package variables and `init`, string operations beyond equality, calls through function values, generics and `defer` are rejected. | The `unsupported` errors in `internal/lower/`, about 45 distinct reasons. Experiments cluster on arithmetic-heavy packages because those lower. |
| Criterion 16, finding a defect nobody pointed the tool at, is open. | [Verifier criteria](VERIFIER_CRITERIA.md). Every result so far confirms a property a person already suspected. |

## Direction

The combination worth building is a verifier that can run with no spec at
all. Static analysers scale to whole programs but are imprecise and give no
witness. tminus is precise and gives a witness but only moves when handed a
spec. Closing that gap turns the existing safety obligations (`div_zero`,
nil dereference, index bounds, shifts, loop exhaustion) into a bounded model
checker for Go panics with concrete inputs attached to every finding. That is
also the only realistic route to criterion 16.

Two things have to land first, because they fix motivation 3 and make the
scan mode usable.

### 1. Specs as Go harness functions

Replace JSON plus SMT-LIB with ordinary Go functions in `*_tminus_test.go`
files, Kani style. Parameters are symbolic inputs, `tm.Assume` adds premises,
`tm.Assert` adds obligations, and sequences, snapshots and reusable predicates
are plain Go statements and helpers. The frontend already lowers a JSON case
into one IR harness function, so this aligns what the user writes with what
the verifier runs.

This is the structural fix for stale proofs. A compiled harness fails
`go test` and gopls on a rename or signature change before any verifier
runs. JSON stays for packages the project does not own (GOROOT, module
cache) and for specs that need unbounded SMT arithmetic. Design, candidates,
survey and first slice: [Harness specs](HARNESS_SPECS.md).

### 2. A CI entry point and a drift signal

A `tminus test ./...` command that discovers harnesses and specs, verifies
them and exits nonzero on failure. One line in CI reruns every proof on
every commit. Because lowering is deterministic (criterion 10), the hash of
each harness's lowered IR is a free drift signal: record it with the result
and report "verdict unchanged, covered code changed" so a reviewer sees that
a proof's subject moved even when it still holds.

### 3. Spec-less safety scan

`tminus scan ./pkg` generates, for every exported function, a harness with
all parameters symbolic and no postcondition, and reports every reachable
safety violation with its witness. Most of the mechanism exists: this is spec
generation over the current pipeline.

Expected noise: pointer parameters always yield a nil-dereference witness.
Report everything at first, rank witnesses that need only nil or zero inputs
lowest, and let a one-line `tm.Assume` silence a finding. Inferring
preconditions from call sites is later work.

### 4. Coverage driven by measurement

Which of maps, package variables, strings, closures and generics to support
first should not be guessed. Run the lowerer over every non-test function in
a target corpus and histogram the rejection reasons. The metric is the share
of corpus functions that lower. The scan mode produces this histogram as a
by-product.

Pick one corpus. Arithmetic and byte manipulation with few maps and no
goroutines match current strengths: encoding and parsing packages, or Gno
realms where financial arithmetic is the safety-critical part and a harness
already exists.

### 5. Solver performance, when scan demands it

Known timeouts (#9, the `block.insert` case under `experiments/x-tools/`)
matter once scan mode emits many obligations per package. Decide between
per-obligation incremental solving and a bit-vector encoding on measurements
from that workload, not before.

## Not now

- A second language frontend (#28). The META issue #37 already sequences it
  after Go is self-serve. Splitting users across two half-usable frontends
  helps neither.
- More standard-library experiments. Add64 and Duration.Round proofs are good
  demonstrations and do not create users.
- Modular function contracts (a harness's proof becoming an assumption at
  call sites). Valuable, separate design, after the harness format exists.

## Done when

A fresh clone can write a harness in a test file, run one command locally and
in CI, read a counterexample as Go values at a source position, and run the
scan over a package it did not write and get at least one finding that holds
up under native execution.
