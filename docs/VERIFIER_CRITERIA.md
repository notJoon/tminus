# What this tool has to satisfy to be called done

A verifier earns trust by being honest about its own limits, not by printing
`unsat` often. These are the criteria a feature, and eventually the tool, is
held against. Each one names how it is checked, so "done" is a command and not
an opinion.

Three tiers. L0 is a gate on every change. L1 is a gate on calling a feature
finished. L2 is the bar for calling the tool useful to someone other than its
author.

## L0 — never lie quietly

A wrong answer is recoverable. An answer that looks right while resting on
something the tool skipped is not.

1. **No silent skips.** A construct the lowerer does not support is an error
   carrying a source position and the construct's name. It is never omitted
   from the lowered IR. An unsupported operation in a function body may be preserved
   as a terminal trap with a source position and reason. If verification proves that evaluation
   point reachable under the current premises and reported bounds, it reports an error.
   An `unsat` or `vacuous` verdict requires proving the site unreachable. When
   reachability is inconclusive, an ordinary counterexample can still establish `sat`.
   *Check:* a rejection test per construct asserting both the position and the reason appear.
2. **No silent drops in the spec.** A spec naming something that does not
   resolve — a function, a field path, a contract key, a declaration — is a
   spec error. It never degrades into a weaker query. *Check:* a rejection
   test per spec field, with a typo and with a wrong path.
3. **Every assumption reaches the verdict.** Whenever a result depends on an
   abstracted call, a recursion cutoff, an interface summary, or any other
   bound, the verdict is reported as conditional and the assumed sites are
   listed. This holds for `sat` as much as for `unsat`: an unconstrained
   abstract result can manufacture a counterexample that matches no real
   execution. *Check:* a pair of specs differing only in whether a callee is
   abstracted, asserting the flag and the listed sites.
4. **Bounds are obligations, not silence.** Exhausting loop fuel, recursion
   depth, or an implementor cap produces either an obligation or a reported
   assumption. Unsupported-site reachability is checked regardless of the safety-check
   option. Bounds or abstractions reached first are reported as before. A bound that is reached and not mentioned is a defect. *Check:*
   a spec whose loop needs more fuel than it is given must not come back a
   clean `unsat`.
5. **`unknown` and `timeout` are not `unsat`.** They are distinct verdicts and
   a suite that expects `unsat` fails on them. *Check:* a spec run under a
   very short timeout.

## L1 — the tool is not the thing being trusted

Every mechanism needs an oracle that is not the mechanism itself.

6. **Both directions, per feature.** A correct postcondition returns `unsat`
   and a deliberately wrong one returns `sat`. A feature with only `unsat`
   tests is untested: a verifier that proves everything is indistinguishable
   from one that proves nothing. *Check:* paired specs in `testdata/<suite>`.
7. **Agreement with real execution.** For fixtures that can run, a native Go
   execution of the same inputs agrees with the verifier about the result and
   about whether it traps. *Check:* the oracle suites under
   `internal/semantics/`.
8. **Mutation sensitivity.** Mutating the function under verification makes at
   least one spec fail. A suite that survives a mutated target is pinning
   nothing. *Check:* `mise run mutate structs` and `mise run mutate controlflow`.
   Each task verifies the unchanged suite, then requires a correct spec to flip
   from `unsat` to `sat` for each mutation in an isolated copy.
9. **Vacuity.** A spec whose premises cannot be satisfied is reported as
   `vacuous`. *Check:* `testdata/boundaries/vacuity.spec.json` covers
   contradictory preconditions, an impossible contract, and the same contract
   on an unreachable branch.
10. **Determinism.** The same inputs produce the same verdict, the same
    obligation count and byte-identical lowered IR. *Check:* existing fixtures
    are compared byte for byte on every change.
11. **A pinned solver.** Verdicts are produced against a known solver version,
    because solver behaviour differs in ways that change results. *Check:* CI
    pins Z3 rather than taking the runner image's.
12. **No performance regression without a reason.** A change that slows the
    existing suites is reported with measurements, not discovered later.
    *Check:* per-suite solver time before and after, with the method stated.

## L2 — useful to someone who did not write it

13. **Verifies code in place.** A property is checked against the original
    package, not a copy edited until it lowers. Extracting code to make it
    verifiable moves the thing being verified. *Check:* a spec whose
    `package_dir` is an unmodified third-party package.
14. **States what it did not check.** The result distinguishes obligations that
    reached the query from those that did not, and names specs it skipped.
    A verdict without that scope is not reviewable.
15. **Counterexamples are interpretable.** A `sat` identifies which obligation
    failed and where, with enough of the model to see why. *Check:* the CLI tests pin a wrong quotient, an observed field and an
    abstract call result in the failing obligation’s model. CLI tests also check an observed array, a nil pointer and a boxed pointer.
16. **Finds a defect nobody pointed it at.** The tool produces a counterexample
    for a real defect in code it was not told was broken. Confirming a known
    bug is a regression test; finding an unknown one is the capability.
    *Check:* not met yet. This is the open milestone.

## Where the tool stands against this

Met: 1, 2, 3, 4, 5, 6, 7, 8, 9 (whole-spec vacuity), 10, 11, 12, 13, 14, 15.

Gaps, each worth its own issue:

- **9, per-obligation vacuity.** Counting individual obligations on unreachable
  paths remains open.
- **16, independent discovery.** Partly met. Given one property derived from a
  language specification, and no hint about where to look, the tool produced
  counterexamples against an unmodified package that turned out to be three
  real defects, each carrying a witness readable from its model alone. Two
  things keep this from being settled. The defects were already known to this
  project from reading code, so the run is a rediscovery rather than a
  discovery. And an earlier attempt at the same property returned five
  counterexamples that were not real, which only an external oracle rejected;
  the contract and model work since then removed them, but the rate was not
  visible from the tool's own output at the time.

## How much of this a machine can decide

Fourteen of the sixteen are checkable by running something. Grouping them by
the mechanism matters more than the count, because one checker covers several.

**Invariants over the result JSON.** Criteria 3, 4, 5, 9, 14 and 15 are all
assertions about a report, not about any one feature: assumptions present
implies the verdict is marked conditional; a bound that was reached appears
somewhere; `timeout` and `unknown` never satisfy an `unsat` expectation; a
vacuous spec is labelled; the included and excluded obligation counts add up;
a `sat` carries a model. One checker reading every suite's report enforces all
six, and each new suite is covered the day it is added.

**Conventions over `testdata`.** Criterion 6 is a naming rule: every
`<name>_correct` has a `<name>_wrong` sibling with the opposite expectation.
Criterion 2 is a coverage rule: every field of the spec struct appears in the
rejection table, which reflection can verify, so a new spec field cannot be
added without a test for rejecting a bad value in it. Criterion 1 is the weaker
sibling — a rejection test per construct, with a lint that error paths in the
lowerer carry a position.

**Repeat and compare.** Criterion 10 is lowering twice and diffing bytes, plus
the golden IR comparison already run on every change. Criterion 11 is asserting
the solver version equals the pinned one, so a drift fails loudly instead of
changing verdicts quietly.

**On demand, not per commit.** Criterion 8 needs a mutation run over a fixture,
which is too slow for every push. Criterion 13 needs an unmodified third-party
package, which CI has no copy of. Both belong in tasks someone runs
deliberately, with their results recorded.

**Reported, not gated.** Criterion 12 is measurable but wall time on a shared
runner is noisy enough that a threshold would either miss regressions or fire
on nothing. Obligation count and query size are the stable numbers to gate on;
timing is reported alongside and read by a person.

**Not a check.** Criterion 16 is a milestone. No test can assert that the tool
found something nobody knew about; the evidence is a counterexample and the
issue it gets filed as.

## What these criteria deliberately do not require

Completeness. A bounded verifier that reports its bounds honestly is useful; one
that hides them to look complete is not. An `unsat` here means "no
counterexample within the stated bounds and assumptions", and every criterion
above exists to keep that sentence true and visible.
