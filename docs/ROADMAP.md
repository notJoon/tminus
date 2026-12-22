# Roadmap for production use of Go safety scans

Updated 2026-12-22.

The first release target is a team running `tminus scan` on its own Go packages
in pull requests. A reviewer should be able to answer three questions from the
report: what new behavior can I reproduce, is the call valid for this API, and
which functions did the scanner stop checking?

Today the scanner accepts one package directory, checks exported functions and
methods, and can replay counterexamples with native Go. JSON reports already
carry verdicts, assumptions, timeout stages and playback outcomes. CI exercises
the verifier and repository-owned proofs. The work below adds a scan workflow
that a package owner can trust on their own PRs. See the [CLI reference](CLI.md)
and [verifier criteria](VERIFIER_CRITERIA.md) for existing guarantees.

## 1. Establish a pilot baseline

Choose 3–5 packages maintained by the adopting team. Include functions the team
would want checked on every change and identify an owner who can judge their
calling conventions. Pin the package revisions, verifier and toolchain versions,
per-function timeout and PR wall-time budget. Run one scan per package and
retain the JSON reports alongside the package revisions.

**Exit criterion.** The owner can account for every exported function or method.
For each package, record how many reached IR, received a verdict, generated at
least one safety obligation, and received a verdict with a reported obligation.
Break out conditional verdicts, timeouts and unsupported functions. Record a
package discovery failure as an incomplete run. Repeat the run on the same
revision and explain any changes in coverage or findings. Use this baseline to
pick one recurring Go blocker and one recurring source of triage work.

## 2. Expand the Go subset where it buys checks

Group pilot rejections by their first blocker and timeouts by stage. Candidate
features include string/byte conversions, operations on slices of structs and
calls through interfaces. Choose the next change using the affected pilot
functions. Run the same packages with the same budgets after each change.

**Exit criterion for each extension.** Show which previously blocked functions
now reach a verdict on a reported safety obligation. Record separately the
functions that reach another blocker or require a new assumption. Include a
Go regression case with a known outcome and keep model bounds and assumptions
visible in the result. Use the existing [standard-library calibration
script](../scripts/scan_stdlib.py) as a second comparison across releases.

## 3. Make a finding reviewable

Develop triage alongside coverage. Report native playback and API validity
separately. A nil receiver may reproduce a panic even when the caller violated
a documented precondition. A receiver reconstructed with private fields may
reproduce a panic even when its state has no known public construction path.
Show the input, source location, assumptions, playback result or skip reason,
and evidence for any classification. Leave uncertain cases open for the owner.

**Exit criterion.** Review the historical calibration findings and a known
regression from a pilot package, including its fixed revision. The owner can
find the regression in the affected revision, replay it, and see it disappear
after the fix. Expected panics, unresolved findings and skipped replays remain
visible. Record review time and owner dispositions for the pilot.

## 4. Report changes on pull requests

Compare the base and head reports per package. The existing `--baseline`
reports IR hash changes for matching rows; its hash identifies changes to the
verified code. Finding comparison also needs to distinguish the package,
function or method, and failing operation across ordinary source-line edits.
Report new, continuing and resolved findings alongside lost coverage. Treat a
missing report, a timeout or an unsupported function as incomplete evidence
when deciding whether a previous finding is resolved.

**Exit criterion.** Exercise the comparison with two packages that have a
same-named function, a line-only edit, a new finding, a fix, and a function
that becomes unsupported. Each produces the expected PR summary. A failed scan
or unreadable report is visible in CI. Preserve the full reports for inspection.

## 5. Qualify a narrowly scoped PR gate

Start in report-only mode. Before the pilot, agree with the owners on an
observation window, maximum scan duration and tolerable review workload. Track
new findings, owner-confirmed defects, expected behavior, unresolved cases,
coverage losses and time spent reviewing. Repeat candidate blocking findings
on an unchanged revision to check stability.

**Release criterion.** Owners can reproduce a representative regression from
a clean checkout, recognize the fix in the PR report, and review scans within
the agreed budgets. Enable opt-in blocking only for new findings in a class
whose playback, call validity and stability the pilot has demonstrated. Keep
other classes visible and retain a report-only fallback. Review the pilot
evidence before adding another package or blocking class.

## History

<details>
<summary>2026-12-14–22 · Go harnesses, scan calibration, native replay and initial coverage improvements</summary>

- Go harnesses, CI proof runs and IR drift reporting shipped; single-package safety scans added conditional initialization reporting (#61–62). See the [harness design](HARNESS_SPECS.md).
- At <code>2d35fa0</code>, 11 standard-library packages on Go 1.27 at 5 s/function yielded 445 exports, 128 lowered, 108 decided, 69 with generated obligations and 53 with reported details; 17 timed out at both 5 and 10 s (#63–65).
- Of 29 calibration findings, 22 involved nil receivers; manual review identified no library defect. Native replay reproduced 25, skipped four and refuted none (#66).
- One pointer level per struct input path enabled seven more conditional verdicts in <code>net/netip</code> (#67); loop bounds for bodies that can panic were subsequently corrected (#69).
- Earlier calibration targets were 40% decided and 100 functions with generated obligations. External defect discovery remains open as [verifier criterion 16](VERIFIER_CRITERIA.md).

</details>
