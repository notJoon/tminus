# Roadmap: from pilot scans to a Go verification platform

Updated 2026-12-22.

`tminus` combines zero-spec runtime safety scans (`tminus scan`) with property
harnesses in ordinary Go (`tminus test` over `*_tminus_test.go`) and external
JSON suites (`*.spec.json`). All three frontends lower Go source to the same
checked IR, solve verification conditions with Z3, and can replay `sat`
counterexamples natively with `go test`.

Today the repository proves its own harnesses and JSON specs in CI, fingerprints
lowered programs for IR drift (`--baseline`), and scans a single package
directory at a time. Moving from this baseline to external production adoption
requires maturing three tracks together: **coverage and precision of the
verifier**, **the workflow from an automatic scan finding to a maintained proof
or PR gate**, and **zero-friction distribution and CI performance**.

Every milestone below remains bound by the L0 and L1 guarantees in the
[verifier criteria](VERIFIER_CRITERIA.md): unsupported constructs are never
skipped silently, every abstraction or bound that affects a verdict is reported,
and `timeout` or `unknown` never counts as `unsat`. See the
[CLI reference](CLI.md) and [Go harness and scan reference](GO_REFERENCE.md)
for current behavior.

## Release tiers at a glance

```mermaid
flowchart LR
    T["Today<br/>In-repo proofs &amp;<br/>single-pkg scan"] --> A["Alpha<br/>Friendly-team PR pilot<br/>(report-only)"]
    A --> B["Beta<br/>Self-serve module adoption<br/>&amp; opt-in PR gate"]
    B --> GA["v1.0 (GA)<br/>Modular contracts, type<br/>invariants &amp; stable schemas"]
    GA --> Post["Beyond v1.0<br/>Behavioral equivalence,<br/>relational specs &amp; multi-frontend"]
```

| Tier | Target user and workflow | Scope of `scan` and `test` | Distribution and CI | Gate policy |
| --- | --- | --- | --- | --- |
| **Today** | Repository author running local experiments and repo CI | `tminus test ./...` for harnesses/specs; `tminus scan <DIR>` on one package; `--playback`; `ir_hash` drift | Source build via `mise` (Go 1.27, Rust 1.100, local Z3 5.1.0) | Repo-owned proofs gate `tminus` CI |
| **Alpha** | Partner Go team piloting on 3–5 owned packages in PRs | Multi-package `scan ./pkg/...`; pilot-driven Go subset; API-validity triage classes; PR finding diff; promotion to `tm.Assume` or `VerifyXxx` | Prebuilt binaries bundling `tminus`, `tminus-lower`, and pinned Z3; tagged `tm` module; setup GitHub Action | Report-only on PRs |
| **Beta** | External Go maintainers adopting self-serve across a module | Constructor-backed stateful scans; per-obligation slicing and reachability; standalone `go test` reproducer export | `ir_hash` incremental cache; `tminus.toml` config; SARIF 2.1.0 inline annotations; stable Go version matrix | Opt-in blocking on qualified finding classes |
| **v1.0 (GA)** | Production engineering teams verifying layered Go services and libraries | Modular function contracts (`enforce` / `replace`); inductive type invariants; full Go harness parity with JSON specs; finite maps and `%w` errors | Versioned JSON/SARIF schemas, frozen `tm` v1 API, compatibility and deprecation guarantees | Policy-driven blocking for proofs, contracts, and qualified scans |
| **Beyond v1.0** | High-assurance Go and deterministic smart-contract teams | PR base-vs-head behavioral equivalence; relational/round-trip property synthesis; bounded concurrency; Gno frontend | Persistent daemon / LSP for sub-second editor and coding-agent feedback | Differential regression and invariant gates |

See [Execution order](#execution-order) for the dependency graph and build
sequence from an initial baseline release through v1.0.

---

## Alpha — friendly-team PR pilot (report-only)

The Alpha target is a partner Go team running `tminus scan` and `tminus test`
on its own pull requests without building the verifier from source. From a PR
report, a reviewer must be able to answer three questions: **what new behavior
can I reproduce, is the call valid for this API, and which functions or checks
did the verifier stop checking?**

### A1. Ship a hermetic toolchain and `tm` module

Adopters cannot install Rust 1.100 and compile Z3 5.1.0 on every runner, and
linking against an unpinned system Z3 silently changes verdicts (violating
[criterion 11](VERIFIER_CRITERIA.md)).

- Build release archives for `linux/amd64`, `linux/arm64`, and `darwin/arm64`
  that bundle `tminus`, `tminus-lower`, and the pinned Z3 library so `tminus`
  resolves its companion binary and solver without `TMINUS_LOWER` or
  `LIBRARY_PATH` setup.
- Have `tminus --version` report the runner version, `tminus-lower` revision,
  and exact Z3 version in human and `--json` metadata.
- Decouple the Go frontend floor from bleeding-edge Go so modules targeting the
  current supported stable Go releases load cleanly.
- Tag `github.com/notJoon/tminus/tm` as a zero-dependency `v0.x` Go module and
  publish a minimal GitHub Action that installs the pinned release archive.

**Exit criterion.** On clean Linux and macOS environments without Rust or a
preinstalled Z3 library, installing the release archive and running
`go get github.com/notJoon/tminus/tm@latest`, `tminus test ./...`, and
`tminus scan ./pkg --playback` on an external module completes in under two
minutes with matching solver fingerprints.

### A2. Establish a multi-package pilot baseline

`tminus test` already discovers `[PATTERN...]` across a module, whereas
`tminus scan` currently accepts only a single directory.

- Extend `tminus scan` to accept package patterns (`./...`, `./pkg/...`) using
  the same module-boundary, build-constraint, and directory-skip rules as
  `tminus test`, qualifying row IDs with the package import path so same-named
  symbols across packages never collide.
- Add an invocation-level concurrency and wall-time budget alongside the
  per-function `--timeout` so one slow package cannot starve a PR job.
- Select 3–5 packages maintained by the adopting team with an owner who can
  judge their calling conventions. Pin the package revisions, tool and solver
  versions, per-function timeout, and PR wall-time budget, and retain the
  baseline JSON reports.

**Exit criterion.** The owner can account for every exported function and method
across the pilot packages in one multi-package report: how many reached IR,
received a verdict, generated at least one safety obligation, and reported
obligation details, broken out by conditional verdicts, timeout stages,
unsupported constructs, and package-load failures. Repeating the scan on the
same revision produces identical verdicts, obligation counts, and `ir_hash`
values.

### A3. Expand the Go subset where it unlocks pilot checks

Group pilot rejections by their first blocker and timeouts by stage, and prioritize
extensions by verified functions unlocked per unit of complexity:

- **Bytes, strings, and loops:** `[]byte` ↔ `string` conversions, non-constant
  string byte indexing and slicing, `for ... range` over slices, arrays, and
  byte strings, and bounded `copy` / `append` on modeled slice windows.
- **Composite collections:** arrays and slices of structs (and pointer elements
  within the stated aliasing and depth rules; see
  [value representation](specification.md#value-representation)).
- **Open call boundaries in scans and harnesses:** function-typed parameters
  and unconfigured interfaces (`io.Reader`, `io.Writer`, `error`) lowered as
  explicit conditional summaries rather than hard lowering errors, plus verified
  intrinsic summaries for ubiquitous pure helpers in `bytes`, `strings`,
  `slices`, and `strconv`.

**Exit criterion for each extension.** Ship paired `unsat`/`sat` specs
([criterion 6](VERIFIER_CRITERIA.md)), native execution oracle cases
([criterion 7](VERIFIER_CRITERIA.md)), and explicit assumption entries whenever
a summary abstracts behavior ([criterion 3](VERIFIER_CRITERIA.md)). Record on
both the pilot packages and the
[standard-library calibration script](https://github.com/notJoon/tminus/blob/main/scripts/scan_stdlib.py)
which previously blocked functions reach a decided safety obligation, which hit
a second blocker, and whether the calibration targets (≥40% decided, ≥100
functions with generated obligations) are met.

### A4. Make findings reviewable and connect `scan` to `test`

Separate mechanical execution validity (`playback`) from API call validity, and
give owners a concrete path to turn noisy findings into maintained specs without
hiding results.

- **Close avoidable playback skips:** permit native playback when the only
  assumption is package initialization (`go test` runs the real initializers),
  materialize default concrete strings for unconstrained symbolic strings, and
  issue a secondary size-bounded solver query when a witness slice exceeds the
  65,536-element playback limit.
- **Classify without suppressing:** attach deterministic `classification`
  evidence to each `sat` row — `nil_receiver`, `unexported_state` (receiver or
  input depends on unexported fields), `caller_contract_candidate` (direct
  parameter arithmetic/index guard), or `unconditional_public_input` (reproduced
  through public types with no unexported-state or abstract-call assumptions).
- **Rank by witness specificity:** order unconditional, nontrivial counterexamples
  ahead of zero, nil, or empty-slice witnesses while leaving every row in the
  report.
- **Define the disposition workflow:** an owner resolves a finding by fixing the
  code, stating a runtime-enforced entry premise (`tm.Assume`) at the top of the
  function, or writing a `VerifyXxx` harness in `*_tminus_test.go` that
  constructs valid state through the public API.

**Exit criterion.** All 29 historical stdlib calibration findings replay without
avoidable skips and carry deterministic classifications. On a historical or
seeded regression in a pilot package, the owner locates the regression in the
affected revision, replays it natively, and sees it disappear after the fix,
while expected panics and unresolved findings remain visible.

### A5. Report semantic changes on pull requests

`--baseline` currently detects `ir_hash` drift on matching row IDs. Pull-request
review also requires matching findings across ordinary line-number edits and
distinguishing a genuine fix from lost coverage.

- Add `tminus diff <BASE.json> <HEAD.json>` (and PR summary rendering) keyed by
  a line-shift-tolerant finding identity: package import path, target symbol,
  obligation kind, and normalized operation site.
- Partition PR changes into four explicit buckets:
  1. **New findings** (`sat` in head, absent in base),
  2. **Confirmed resolutions** (`sat` in base, `unsat` in head with the
     obligation still generated),
  3. **Inconclusive resolutions** (`sat` in base, but head timed out, became
     unsupported, failed package loading, or dropped the target — never reported
     as fixed),
  4. **Coverage and proof drift** (`ir_drift` on `VerifyXxx` proofs, newly
     unsupported functions, new timeouts, or newly added assumptions).

**Exit criterion.** Exercise comparison across two packages containing a
same-named function, a line-only edit, a new finding, a confirmed fix, an
`ir_drift` change under an unchanged harness verdict, and a function that
becomes unsupported. Each case produces the expected Markdown and JSON PR
summary, and a missing or unreadable report exits nonzero in CI.

---

## Beta — self-serve adoption, scale, and opt-in PR gates

Alpha proves that findings are trustworthy on a partner team's PRs. Beta makes
`tminus` practical for external Go maintainers to adopt self-serve on full
modules: fast incremental PR runs, fewer false alarms on stateful types, fewer
solver timeouts, ecosystem reporting, and an opt-in blocking gate backed by
evidence.

### B1. Incremental verification via `ir_hash` caching

Re-solving hundreds of unchanged functions on every commit wastes CI budget.
Because `ir_hash` already covers reachable lowered functions, types, package
initializers, contracts, loop bounds, and safety settings, unchanged hashes
identify reusable proofs.

- Cache row outcomes keyed by `(runner_version, lower_revision, solver_version,
  command_mode, ir_hash)`.
- In cached PR runs, reuse decided rows whose key matches the baseline or cache
  artifact (marking them `cached: true` in JSON) and invoke VC generation, Z3,
  and `--playback` only for changed, newly added, or previously timed-out targets.
- Provide `--no-cache` for scheduled full-module audits.

**Exit criterion.** On a multi-package module where a PR edits one leaf
function, cached verification re-runs only affected dependents and produces the
exact verdicts, assumptions, and obligation counts of a cold `--no-cache` run.

### B2. Per-obligation solver scaling and reachability accounting

In single-query solving, one expensive obligation timing out in `solver.check`
hides outcomes for simpler obligations in the same function.

- Check obligations incrementally (via solver `push`/`pop` scopes or
  cone-of-influence slicing) so decided obligations and reproduced
  counterexamples survive even when a sibling obligation hits its budget.
- Close [verifier criterion 9](VERIFIER_CRITERIA.md) (per-obligation vacuity) by
  recording which generated obligations are reachable under the active premises
  and loop bounds versus trivially unreachable.
- Select bit-vector or specialized arithmetic tactics automatically when bitwise,
  shift, or modular operations dominate (building on the
  [integer encoding benchmark](SMT_INTEGER_BENCHMARK.md)), and support a fast
  small-fuel bug-finding pass ahead of full-fuel verification.

**Exit criterion.** Cut the 17 stdlib calibration timeouts and resolve the
tracked `experiments/x-tools` `block.insert` timeout without regressing existing
suite wall times ([criterion 12](VERIFIER_CRITERIA.md)); reports expose
per-row reachable and unreachable obligation counts.

### B3. Constructor-backed stateful sequence scans

Single-call `tminus scan` assigns arbitrary values to unexported receiver
fields, forcing conditional `unexported_state` warnings on types such as
`bytes.Buffer`, `strings.Builder`, or `container/list` whose invariants are
maintained across calls.

- Add an opt-in stateful scan mode (`tminus scan --sequences`) for exported
  types with unexported fields: discover zero-value receivers and exported
  constructors (`NewT`, `ParseT`, factory functions returning `T` or `*T`) and
  verify bounded call sequences (`ctor → m1 → m2`) over shared heap state.
- Distinguish bugs reachable from public constructors from violations that only
  occur under raw struct literal reconstruction.

**Exit criterion.** On stateful stdlib types and repository fixtures (such as
`testdata/ringbuffer`), constructor-backed scans eliminate unreachable
unexported-field false alarms while catching a multi-call state-transition bug
that single-call scan either misses or leaves conditional.

### B4. Project configuration, standalone `go test` export, and SARIF

External adopters need repository-level configuration and native integration
with standard Go and GitHub review workflows.

- **Module configuration (`tminus.toml`):** configure package patterns,
  generated-code exclusions (`*.pb.go`, mocks), default `--timeout` and loop
  fuel, blocking classes, and reviewed owner dispositions bound to
  `(finding_identity, ir_hash)` so suppressions expire automatically when
  verified code changes.
- **Concrete regression export (`--emit-test`):** convert any `reproduced`
  counterexample from `scan` or `test` into a standalone `_test.go` regression
  test using only the Go standard `testing` package, runnable with plain
  `go test` without `tminus` installed.
- **SARIF 2.1.0 (`--sarif`):** emit code-scanning results with source locations,
  reconstructed Go inputs, assumptions, and playback status for inline PR
  annotations.

**Exit criterion.** An engineer unfamiliar with `tminus` installs the tool,
configures a module, exports a standalone `go test` reproducer from a finding,
and views inline PR annotations using only the public documentation, passing the
checks in the [usability checklist](https://github.com/notJoon/tminus/blob/main/usability_checklist.md).

### B5. Qualify an opt-in PR gate and close criterion 16

Graduate from report-only runs to narrow, high-confidence blocking gates, and
validate discovery power on code outside the repository and standard library.

- Track new findings, owner-confirmed defects, expected panics, coverage losses,
  rerun stability, and review duration over an agreed observation window on
  pilot repositories.
- Enable opt-in blocking (`--fail-on`) strictly for failed `VerifyXxx` proofs
  and newly introduced `scan` findings in classes whose playback, call validity,
  and determinism are proven (starting with `reproduced` +
  `unconditional_public_input`), retaining report-only output for other classes
  and a one-flag fallback.
- Scan an external corpus of unmodified open-source Go modules (binary and text
  parsers, network/address utilities, codecs, compact data structures) ranked by
  lowering coverage.

**Beta release criterion.** Pilot owners reproduce a representative regression
from a clean checkout, see the fix clear the PR gate, and review PR reports
within agreed time budgets; and [verifier criterion 16](VERIFIER_CRITERIA.md) is
closed by at least one real defect in an unmodified external Go module confirmed
by native playback and acknowledged upstream.

---

## v1.0 (GA) — compositional Go verification platform

Beta scales single-package and bounded-sequence checking across a module, but
every `VerifyXxx` harness still inlines reachable callees and stops or abstracts
at module boundaries. v1.0 adds compositional reasoning so proofs scale with
call-graph depth, closes the remaining expressiveness gap between Go harnesses
and JSON specs, and locks compatibility contracts for long-term production use.

### C1. Modular function contracts (`enforce` and `replace`)

As noted in the [harness design](HARNESS_SPECS.md), proving a harness today
does not automatically give callers of the tested function a verified summary.

- Allow attaching a Go contract (preconditions, postconditions, and explicit
  mutation/frame bounds) to a function or method.
- **Enforce mode:** verify the target implementation against its contract over
  all symbolic inputs within stated bounds.
- **Replace mode:** when verifying callers, assert the callee's precondition as
  a call-site safety/contract obligation and assume its postcondition and frame
  without inlining the callee body. Record the contract dependency in the
  verdict and include the contract in `ir_hash` invalidation.

**Exit criterion.** A layered Go call graph that times out under full callee
inlining verifies within budget using modular contracts, and mutating either the
callee's guarantee or a caller's argument precondition flips the corresponding
proof from `unsat` to `sat` ([criterion 8](VERIFIER_CRITERIA.md)).

### C2. Inductive type invariants over unexported state

Bounded constructor sequences (`B3`) check sequences up to length *k*; type
invariants prove safety across arbitrarily many calls.

- Support package-level representation invariants (`valid(t *T) bool`) on
  structs with unexported fields.
- Verify the base case on every exported constructor and zero-value entry point
  (if valid), and verify the inductive step on every exported method: assuming
  `valid` on entry, the method neither panics nor returns with `valid` broken
  (including across panics/defers when specified).

**Exit criterion.** Prove an exported stateful container panic-free and
invariant-preserving inductively without unrolling call sequences, and detect an
invariant-breaking field mutation in any exported method.

### C3. Full capability parity for Go harnesses

Eliminate the need to drop down to raw SMT-LIB strings in `*.spec.json` for
advanced Go verification scenarios:

- **External-package harnesses:** allow `*_tminus_test.go` (or dedicated harness
  packages) to verify unowned third-party and `GOROOT` packages without editing
  their directories, preserving [criterion 13](VERIFIER_CRITERIA.md) in pure Go.
- **Rich harness primitives:** add mid-body symbolic choices (`tm.Any[T]()`),
  expected-panic assertions (`tm.AssertPanics`), and explicit local abstraction
  controls (`tm.Opaque` / deterministic uninterpreted pure helpers).

**Exit criterion.** Existing Go standard-library and third-party suites under
`experiments/` (other than tests specifically exercising unbounded mathematical
SMT integer theories) run with equivalent verdicts and assumptions as Go
harnesses.

### C4. Richer Go semantics and v1 stability guarantees

- **Maps, closures, and error chains:** model symbolic finite maps (`map[K]V`
  read, comma-ok lookup, write, delete, and `len` over comparable scalar/string
  keys), closures capturing local variables, and `%w` wrapped error chains
  (`errors.Is` and `errors.As`).
- **Compatibility guarantees:** version the JSON report (`schema_version`) and
  `tminus.toml` schemas, freeze the `github.com/notJoon/tminus/tm` v1 API, and
  enforce deprecation warnings and migration guides before breaking changes.

**v1.0 release criterion.** All L0, L1, and L2 [verifier criteria](VERIFIER_CRITERIA.md)
(including criteria 9 and 16) are met and continuously enforced in CI; JSON,
SARIF, CLI, and `tm` v1 contracts carry compatibility tests; and blocking PR
gates run reliably in production across multiple independent Go repositories.

---

## Beyond v1.0 — what fuzzers and linters cannot do

Once compositional Go verification is self-serve, the post-1.0 roadmap focuses
on properties where symbolic reasoning holds a structural advantage over
`go test -fuzz` and syntactic linters:

- **D1. Differential behavioral equivalence on PRs (`tminus diff-equiv`).** Lower
  both the base and head revisions of modified functions into a shared
  relational query that checks whether any valid input produces a different
  return value, heap mutation, or panic outcome. Proves performance rewrites,
  bit-manipulation fast paths, and refactors behaviorally identical — or emits
  the exact input and generated `go test` case showing the behavioral change.
- **D2. Automatic relational and metamorphic checks.** Detect common
  multi-function algebraic pairs from signatures (`Encode`/`Decode`,
  `Marshal`/`Unmarshal`, `Parse`/`String`, `Clone`/`Equal`, `Compare`/`Less`
  ordering laws) and propose or run round-trip harnesses confirmed by native
  playback, catching silent logic corruption that never panics.
- **D3. Sub-second editor (LSP) and coding-agent oracle loop.** Run a warm
  incremental verification daemon backed by the `ir_hash` dependency graph so
  IDEs and autonomous coding agents receive formal counterexamples, minimal
  failing input traces, and machine-readable premise/fix diagnostics during
  authoring and refactoring.
- **D4. Bounded concurrency and second language frontends over `tminus-ir`.**
  Explore bounded-interleaving checks for small channel/mutex primitives, and
  extend first-class `scan`, harness, and invariant workflows to deterministic
  smart-contract languages such as Gno (building on the existing `tminus-ir`
  separation and `harness/` experiments) where arithmetic, authorization, and
  inter-realm invariants protect on-chain state.

---

## Execution order

Items within a release tier are not implemented in label order. Triage and PR
diffing (`A4`, `A5`) precede broad language-coverage expansion (`A3`) so new
lowered functions do not flood pull requests with unclassified nil-receiver or
unexported-state noise. Likewise, caching and solver slicing (`B1`, `B2`)
precede module-wide stateful scans and blocking gates (`B3`, `B5`).

```mermaid
flowchart TD
    W0["0. Baseline release (v0.1.0-alpha)<br/>Tag current CLI, tm package &amp; calibration baseline"]
    A1["A1. Hermetic binaries,<br/>pinned Z3 &amp; setup Action"]
    A2["A2. Multi-package scan (./...)<br/>&amp; pilot baseline"]
    A4["A4. Playback gap fixes,<br/>validity classes &amp; harness loop"]
    A5["A5. Line-shift-tolerant<br/>PR diff (tminus diff)"]
    A3["A3. Pilot-driven Go subset<br/>&amp; conditional boundary summaries"]
    B1["B1. ir_hash incremental<br/>verification cache"]
    B2["B2. Per-obligation slicing,<br/>Criterion 9 &amp; arithmetic tactics"]
    B4["B4. tminus.toml, --emit-test<br/>&amp; --sarif annotations"]
    B3["B3. Constructor-backed<br/>stateful scans (--sequences)"]
    B5["B5. Opt-in PR gate (--fail-on)<br/>&amp; external corpus (Criterion 16)"]
    C1["C1. Modular contracts<br/>(enforce / replace)"]
    C2["C2. Inductive type invariants"]
    C3["C3. External-pkg harnesses<br/>&amp; rich tm primitives"]
    C4["C4. Symbolic finite maps,<br/>%w errors &amp; frozen v1 schemas"]
    D1["D1–D4. Beyond v1.0<br/>Diff-equiv, relational specs, LSP &amp; Gno"]

    W0 --> A1
    W0 --> A2
    A1 --> A5
    A2 --> A4
    A2 --> A5
    A4 --> A5
    A5 --> A3
    A3 --> B1
    A3 --> B2
    A4 --> B4
    B1 --> B5
    B2 --> B3
    B2 --> B5
    B4 --> B5
    B3 --> B5
    B5 --> C1
    B5 --> C3
    B5 --> C4
    C1 --> C2
    C2 --> D1
    C3 --> D1
    C4 --> D1
```

| Order | Items | Parallelism and dependencies | Why it runs at this point |
| --- | --- | --- | --- |
| **0. Anchor** | Baseline tag (`v0.1.0-alpha`) | Current verified `main` | Gives `github.com/notJoon/tminus/tm` an importable version tag and pins a reproducible reference binary/commit before pilot changes begin. |
| **1. Pilot entry** | `A1` + `A2` | Run in parallel after **0** | `A1` makes CI runners reproducible without compiling Rust/Z3; `A2` scans multiple packages in one bounded invocation and records the pilot rejection histogram. |
| **2. PR signal** | `A4` → `A5` | `A4` after `A2`; `A5` after `A1`, `A2`, `A4` | Fixes avoidable playback skips, separates API-validity classes from defects, and builds line-shift-tolerant PR diffs before coverage increases finding volume. |
| **3. Coverage loop** | `A3` (iterative) | After `A5` (**completes Alpha**) | Implements top pilot blockers (`[]byte`/`string`/`range`, conditional interface/callback summaries, `copy`/`append`, struct slices) one slice at a time, measuring each slice through `A2` and `A5`. |
| **4. Scale core** | `B1` + `B2` | Run in parallel after `A3` | `B1` skips unchanged `ir_hash` targets on PRs; `B2` isolates slow obligations, closes Criterion 9, and cuts Z3 timeouts as module size grows. |
| **5. Self-serve & state** | `B4` + `B3` | `B4` after `A4`/`A5`; `B3` after `B2` | `B4` adds `tminus.toml`, standalone `go test` export, and SARIF; `B3` eliminates `unexported_state` noise via bounded constructor sequences. |
| **6. Gate & discovery** | `B5` | After `B1`–`B4` (**completes Beta**) | Qualifies narrow opt-in PR blocking on pilot evidence and scans unmodified external Go modules to close Criterion 16. |
| **7. Compositional GA** | `C1` → `C2`, alongside `C3` + `C4` | `C2` builds on `C1`'s summary checks; `C3` and `C4` run in parallel (**completes v1.0**) | Replaces deep call-graph inlining with modular contracts and inductive type invariants, achieves full Go harness parity, and freezes v1 schemas/APIs. |
| **8. Post-1.0 frontier** | `D1` → `D2`, `D3`, `D4` | After v1.0 stability | Extends modular summaries and `ir_hash` caching to PR behavioral equivalence, round-trip synthesis, warm LSP/agent feedback, and Gno verification. |

### Sequencing guardrails

- **No silent soundness trade-offs for coverage.** Raising Decided % by dropping
  alias checks, hiding loop exhaustion, or treating `timeout` as clean violates
  L0 and invalidates every downstream cache (`B1`) and gate (`B5`).
- **No coverage expansion without triage measurement.** Every `A3` or `C4`
  language extension must record both newly decided obligations and newly
  introduced conditional assumptions on the calibration and pilot baselines.
- **No blocking PR gates on unvalidated finding classes.** Every new check or
  language model starts in report-only mode and earns opt-in blocking status
  through measured playback accuracy and owner dispositions.
- **No second language frontend before Go is self-serve.** `tminus-ir` stays
  language-agnostic, but product work on non-Go frontends (`D4`) waits until Go
  reaches self-serve Beta/v1.0 maturity so users are not split across two
  incomplete workflows.

## History

<details>
<summary>2026-12-14–22 · Go harnesses, scan calibration, native replay and initial coverage improvements</summary>

- Go harnesses, CI proof runs and IR drift reporting shipped; single-package safety scans added conditional initialization reporting (#61–62). See the [harness design](HARNESS_SPECS.md).
- At <code>2d35fa0</code>, 11 standard-library packages on Go 1.27 at 5 s/function yielded 445 exports, 128 lowered, 108 decided, 69 with generated obligations and 53 with reported details; 17 timed out at both 5 and 10 s (#63–65).
- Of 29 calibration findings, 22 involved nil receivers; manual review identified no library defect. Native replay reproduced 25, skipped four and refuted none (#66).
- One pointer level per struct input path enabled seven more conditional verdicts in <code>net/netip</code> (#67); loop bounds for bodies that can panic were subsequently corrected (#69).
- Earlier calibration targets were 40% decided and 100 functions with generated obligations. External defect discovery remains open as [verifier criterion 16](VERIFIER_CRITERIA.md).

</details>
