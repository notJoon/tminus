# Command-line reference

```text
tminus [OPTIONS] <PATH>...            # verify JSON specs
tminus test [OPTIONS] [PATTERN]...    # verify Go harnesses and JSON specs (default ./...)
tminus scan [OPTIONS] <PACKAGE>       # check runtime safety of exported functions
```

Run `tminus --help` for the same summary. Options go before or after the subcommand. Paths go after it.

## Commands

### tminus PATH...

Each `PATH` is a `*.spec.json` file or a directory. Directories are searched recursively for `*.spec.json` files, in sorted order. Go harnesses are not run. See the [spec file reference](specification.md).

### tminus test [PATTERN...]

Discovers `*.spec.json` files and packages with active [harness files](GO_REFERENCE.md#harness-files). The default pattern is `./...`.

| Pattern | Searches |
| --- | --- |
| `dir` | `dir` only. |
| `dir/...` | `dir` and the directories below it. |

Recursive discovery skips nested modules (directories with a `go.mod`), `vendor`, `testdata`, directories starting with `.` or `_`, directories marked as caches by `CACHEDIR.TAG`, and Cargo `target` directories. Pass a skipped directory explicitly to include it. Overlapping patterns run each discovered package or spec file once, in order of first discovery. Duplicate spec IDs are input errors.

### tminus scan PACKAGE

Checks one package directory. A `./...` pattern or a file is a usage error. See [Safety scans](GO_REFERENCE.md#safety-scans) for the targets and input model.

## Options

| Option | Default | Description |
| --- | --- | --- |
| `--only <ID>` | — | Verifies one spec ID. For harnesses, the `VerifyXxx` name. For scans, `Function` or `Type.Method`. An unmatched ID suggests up to five close names. |
| `--timeout <SECS>` | `60` | Wall-clock budget per spec, at least 1. See [Timeouts](#timeouts). |
| `--playback` | off | Replays `sat` counterexamples natively with `go test`. `tminus test` and `tminus scan` only. See [Native playback](specification.md#native-playback). |
| `--json <FILE>` | — | Writes the [JSON report](#json-report). |
| `--out <FILE.md>` | — | Writes the Markdown report printed to stdout. |
| `--baseline <REPORT.json>` | — | Compares each spec's IR hash with a previous JSON report. See [IR drift](#ir-drift). |
| `--raw-model` | off | Prints raw solver values in counterexamples. |

## Exit status

| Status | Meaning |
| --- | --- |
| `0` | Every row passed. |
| `1` | At least one row failed, timed out, or recorded an error, including input errors. |
| `2` | Usage error, empty selection, unmatched `--only` ID, missing `tminus-lower`, unreadable baseline, or a report file that could not be written. |

IR drift and scan playback results never change the exit status. A harness playback that is `spurious`, `error`, or `timeout` fails its row.

## Markdown report

The table has one row per spec with the columns `spec`, `expect`, `verdict`, `result`, and `ms`. Scans add `obligations`. `result` is `pass`, `fail`, `timeout`, or `error`. A row without an expectation never ran.

Details follow the table, one block per row that has something to report: IR drift, the error or timeout stage, `premises unsatisfiable`, assumptions, counterexamples, and the playback result. The last line counts results. Scans append the number of spurious playbacks and the number of scanned functions. [Counterexample reports](specification.md#counterexample-reports) describes how values are shown.

## JSON report

`--json` writes an array with one object per row. The `id` is unique within a report. A repeated ID gets a `#2`, `#3`, … suffix.

| Field | Description |
| --- | --- |
| `id` | Spec ID, or the input path for a row that failed before IDs were known. |
| `expect`, `verdict` | Expected and actual verdict. `expect` is empty for rows that never ran. |
| `elapsed_ms` | Wall time of the row. |
| `check_safety` | Whether runtime safety checks were included. |
| `conditional` | Whether the verdict depends on `assumptions`. |
| `assumptions` | Objects with `kind`, `target`, `location`, and optionally `predicate` or `implementor_limit`. |
| `input_order` | Input names in parameter order. Omitted when empty. |
| `obligations` | Objects with `kind`, `path`, `line`, `col`, `spec`, `predicate`, `included`, and `model`, a map from names to values for a violated obligation. |
| `generated_obligation_count` | Number of obligations after VC generation. Absent if VC generation did not finish. |
| `error` | `null`, or an object with `stage` and `message`. |
| `ir_hash` | SHA-256 [IR fingerprint](#ir-drift). Present when `--json` or `--baseline` is given and lowering succeeded. |
| `ir_drift` | `previous_hash` and `previous_verdict` when the hash differs from the baseline. |
| `playback` | `status` and `detail` when playback ran. |
| `receiver_has_unexported_fields` | `true` when a scanned receiver has unexported fields. Omitted otherwise. |
| `timeout_stage_started_ms` | Worker-relative time at which the last stage began, for a worker killed at its deadline. |

## IR drift

The IR hash covers what a verdict depends on: the harness or spec configuration, the reachable lowered functions and types, package initialization, globals, contracts, and verification settings such as safety checks and loop bounds. It excludes source positions, descriptions, expected verdicts, timings, and the bodies of functions the spec makes opaque.

With `--baseline`, each row whose ID exists in the baseline with a different hash gets an `ir_drift` entry and one of these notices:

```text
covered code changed, verdict unchanged
covered code changed, verdict unsat → sat
```

A row without a baseline entry, or a baseline row without a hash, reports no drift. Save the new report with `--json` to make it the next baseline.

## Timeouts

`--timeout` is a budget per spec. Discovery and lowering are charged to every spec that shares them. The remaining budget covers VC generation, encoding, solving, and playback. A timeout before spec IDs are known is reported against the input path.

A timed-out row names the last stage reached in `error.stage`:

| Stage | Work in progress |
| --- | --- |
| `input`, `lower` | Reading specs, discovery, or Go lowering. |
| `verify` | Worker startup, before the first stage marker. |
| `ir` | Parsing the lowered program. |
| `vc` | Verification condition generation. |
| `encode` | SMT encoding. `generated_obligation_count` is set. |
| `solver.prepare` | Solver setup. |
| `solver.check` | The satisfiability check. |
| `solver.witness` | Reading and decoding a counterexample. |
| `solver` | Other solver driver work, or a timeout returned by the solver. |
| `report` | Building the row. |

## Environment

| Variable | Effect |
| --- | --- |
| `TMINUS_LOWER` | Path to the `tminus-lower` binary. Without it, tminus tries the binary next to `tminus`, then `PATH`, then `go run ./cmd/tminus-lower` inside a checkout. |
| `GNO_DIR` | Replaces `${GNO_DIR}` in a spec's `package_dir`. |

Go commands run offline with `GOTOOLCHAIN=local`. See [Package loading](specification.md#package-loading).
