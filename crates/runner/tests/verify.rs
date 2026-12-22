use std::{fs, path::Path, process::Command};

use tminus_ir::ir::Program;

const QUOTIENT_GOLDEN: &str =
    include_str!("../../../testdata/quotient/quotient.program.golden.json");
const EXCHANGE_GOLDEN: &str =
    include_str!("../../../testdata/exchange/exchange.program.golden.json");

#[test]
fn only_reports_a_missing_spec_after_a_complete_search() {
    let bin = env!("CARGO_BIN_EXE_tminus");
    let absent = Path::new(env!("CARGO_MANIFEST_DIR")).join("does-not-exist");
    let missing_lower = Command::new(bin)
        .env("TMINUS_LOWER", &absent)
        .args(["--only", "X", "test", "."])
        .output()
        .unwrap();
    assert_eq!(missing_lower.status.code(), Some(2));
    let diagnostic = String::from_utf8(missing_lower.stdout).unwrap();
    assert!(diagnostic.contains("TMINUS_LOWER="), "{diagnostic}");
    assert!(!diagnostic.contains("no spec matched"), "{diagnostic}");

    let missing_ir = Command::new(bin)
        .args(["--only", "X"])
        .arg(absent.with_extension("json"))
        .output()
        .unwrap();
    assert_eq!(missing_ir.status.code(), Some(1));
    assert!(
        !String::from_utf8(missing_ir.stdout)
            .unwrap()
            .contains("no spec matched")
    );

    let dir = TempDirGuard::temporary("no-match");
    let report = dir.0.join("report.json");
    let markdown = dir.0.join("report.md");
    fs::write(&report, "old report").unwrap();
    let no_match = Command::new(bin)
        .arg("--json")
        .arg(&report)
        .arg("--out")
        .arg(&markdown)
        .args(["--only", "X"])
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../testdata/quotient/quotient.program.golden.json"),
        )
        .output()
        .unwrap();
    assert_eq!(no_match.status.code(), Some(2));
    assert_eq!(fs::read_to_string(report).unwrap(), "[]");
    assert!(!no_match.stdout.is_empty());
    assert_eq!(fs::read(markdown).unwrap(), no_match.stdout);
    assert!(
        String::from_utf8(no_match.stderr)
            .unwrap()
            .contains("no spec matched X in ")
    );
}

fn cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_tminus"))
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(args)
        .output()
        .unwrap()
}

fn usage_error(args: &[&str], message: &str) {
    let out = cli(args);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stderr).trim_end(), message);
}

#[test]
fn cli_scan_requires_a_package_directory() {
    usage_error(
        &["scan", "./..."],
        "scan takes one package directory, not a pattern: ./... (use tminus test for patterns)",
    );
    for path in ["go.mod", "missing-package"] {
        usage_error(
            &["scan", path],
            &format!("scan takes one package directory: {path}"),
        );
    }
}

#[test]
fn cli_playback_requires_test_or_scan() {
    usage_error(
        &["testdata/safety", "--playback"],
        "--playback replays counterexamples natively and is only supported by tminus test and tminus scan",
    );
}

/// Scans `dir`, returning the exit code, Markdown report and JSON rows.
fn scan_rows(dir: &str, extra: &[&str]) -> (Option<i32>, String, Vec<serde_json::Value>) {
    static RUN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let run = RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let report =
        std::env::temp_dir().join(format!("tminus-scan-{}-{run}.json", std::process::id()));
    let mut args = vec![
        "scan",
        dir,
        "--timeout",
        "30",
        "--json",
        report.to_str().unwrap(),
    ];
    args.extend(extra);
    let out = cli(&args);
    let rows = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
    fs::remove_file(report).unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into(),
        rows,
    )
}

fn playback<'a>(rows: &'a [serde_json::Value], id: &str) -> (&'a str, &'a str) {
    let row = rows.iter().find(|r| r["id"] == id).unwrap();
    let pb = &row["playback"];
    (
        pb["status"].as_str().unwrap_or_default(),
        pb["detail"].as_str().unwrap_or_default(),
    )
}

#[test]
fn scan_playback_preserves_results_and_reproduces_witnesses() {
    let (plain_code, plain_md, plain) = scan_rows("testdata/safety", &[]);
    let (code, md, rows) = scan_rows("testdata/safety", &["--playback"]);
    assert_eq!(code, plain_code);
    assert!(
        !plain_md.contains("spurious") && md.contains(", 0 spurious playback\n"),
        "{md}"
    );
    for (before, after) in plain.iter().zip(&rows) {
        for key in ["id", "verdict", "expect", "error", "conditional"] {
            assert_eq!(before[key], after[key], "{key}: {after}");
        }
        assert!(before["playback"].is_null());
        assert_eq!(
            after["playback"].is_null(),
            after["verdict"] != "sat",
            "{after}"
        );
    }
    for (id, panic) in [
        ("Cell.Read", "nil pointer dereference"),
        ("Aliases", "-> alias"),
        ("Divide", "integer divide by zero"),
        ("EmptySliceIndex", "index out of range [0] with length 0"),
        ("ReadField", "nil pointer dereference"),
        ("FieldSeven", "-> seven"),
        ("FieldAlias", "-> shared"),
    ] {
        let (status, detail) = playback(&rows, id);
        assert_eq!(status, "reproduced", "{id}: {detail}");
        assert!(detail.contains(panic), "{id}: {detail}");
    }
    let shared =
        rows.iter().find(|r| r["id"] == "Aliases").unwrap()["obligations"][0]["model"].clone();
    assert_eq!(
        (&shared["input a"], &shared["*input a"]),
        (&shared["input b"], &"4".into())
    );
}

#[test]
fn scan_playback_rebuilds_composite_inputs() {
    let (_, _, rows) = scan_rows("testdata/playback", &["--playback"]);
    for id in [
        "Shared",
        "Offset",
        "SlicePtr",
        "Rec.Check",
        "Capacity",
        "Far",
        "Ratio",
    ] {
        let (status, detail) = playback(&rows, id);
        assert_eq!(status, "reproduced", "{id}: {detail}");
    }
    assert_eq!(
        playback(&rows, "Distinct"),
        (
            "skipped",
            "no_panic at testdata/playback/playback.go:57:3: input a: symbolic string"
        )
    );
}

#[test]
fn cli_only_requires_a_value() {
    let out = cli(&["scan", "testdata/safety", "--only", ""]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--only"));
}

#[test]
fn cli_scan_suggests_qualified_method() {
    let out = cli(&["scan", "testdata/safety", "--only", "Read"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(
        String::from_utf8_lossy(&out.stderr).trim_end(),
        "no spec matched Read in testdata/safety (did you mean Cell.Read?)"
    );
}

#[test]
fn cli_harness_suggests_case_match() {
    let dir = TempDirGuard::temporary("harness-case");
    fs::write(dir.0.join("example.go"), "package example\n").unwrap();
    fs::write(dir.0.join("go.mod"), "module example\n").unwrap();
    fs::write(
        dir.0.join("example_tminus_test.go"),
        "package example\nfunc VerifyFoo() {}\n",
    )
    .unwrap();
    let out = cli(&["test", dir.0.to_str().unwrap(), "--only", "verifyfoo"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out.stderr).ends_with("(did you mean VerifyFoo?)\n"),
        "{out:?}"
    );
}

#[test]
fn cli_scan_limits_and_sorts_method_suggestions() {
    let guard = TempDirGuard::temporary("methods");
    let dir = &guard.0;
    fs::write(dir.join("go.mod"), "module example\n").unwrap();
    let mut source = String::from("package example\n");
    for name in ["F", "B", "E", "A", "D", "C"] {
        source.push_str(&format!(
            "type {name} struct{{}}\nfunc ({name}) Read() {{}}\n"
        ));
    }
    fs::write(dir.join("methods.go"), source).unwrap();
    let out = cli(&["scan", dir.to_str().unwrap(), "--only", "Read"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .ends_with("(did you mean A.Read, B.Read, C.Read, D.Read, E.Read?)\n")
    );
}

#[test]
fn cli_empty_selection_and_cache_directory() {
    let guard = TempDirGuard::temporary("discovery");
    let dir = &guard.0;
    let cache = dir.join("cache");
    fs::create_dir_all(&cache).unwrap();
    let pattern = dir.join("...");
    let args = ["test", pattern.to_str().unwrap()];
    let message = format!(
        "no input specs found in {} (looked for *.spec.json files and VerifyXxx functions in *_tminus_test.go files)",
        pattern.display()
    );
    usage_error(
        &[dir.to_str().unwrap()],
        &format!(
            "no input specs found in {} (looked for *.spec.json files; use tminus test to also run Go harnesses)",
            dir.display()
        ),
    );
    let empty = cli(&args);
    fs::write(
        cache.join("CACHEDIR.TAG"),
        "Signature: 8a477f597d28d172789f06886806bc55",
    )
    .unwrap();
    fs::write(cache.join("broken.spec.json"), "{").unwrap();
    let cached = cli(&args);
    for out in [empty, cached] {
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stderr).trim_end(), message);
        assert!(out.stdout.is_empty());
    }
}

#[test]
fn cli_recognizes_an_untagged_cargo_target_by_its_metadata() {
    let guard = TempDirGuard::temporary("cargo-cache");
    let dir = &guard.0;
    let target = dir.join("target");
    fs::create_dir_all(&target).unwrap();
    fs::write(target.join("broken.spec.json"), "{").unwrap();
    let pattern = dir.join("...");
    let args = ["test", pattern.to_str().unwrap()];
    let ordinary = cli(&args);
    fs::write(target.join(".rustc_info.json"), "{}").unwrap();
    let cargo = cli(&args);
    let explicit = cli(&["test", target.to_str().unwrap()]);
    for out in [ordinary, explicit] {
        assert!(String::from_utf8_lossy(&out.stdout).contains("broken.spec.json"));
    }
    assert_eq!(cargo.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&cargo.stderr).contains("no input specs found"));
}

#[test]
fn cli_report_write_failure_is_an_output_error() {
    for flag in ["--out", "--json"] {
        let out = cli(&["testdata/exchange/exchange.program.golden.json", flag, "."]);
        assert_eq!(out.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out.stderr).contains("write .:"));
    }
}

#[test]
fn cli_baseline_identifies_invalid_report() {
    let path = "testdata/exchange/exchange.program.golden.json";
    let out = cli(&[path, "--baseline", path]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains(&format!(
        "read baseline {path}: invalid JSON report: invalid type: map"
    )));
}

#[test]
fn cli_version_names_the_binary() {
    let out = cli(&["--version"]);
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        concat!(
            "tminus ",
            env!("CARGO_PKG_VERSION"),
            " (",
            env!("TMINUS_REVISION"),
            ")\n"
        )
    );
}

#[test]
fn cli_scan_help_describes_the_package_and_ids() {
    let out = cli(&["scan", "--help"]);
    assert!(out.status.success());
    let help = String::from_utf8_lossy(&out.stdout);
    for text in ["Go package directory to scan", "Function", "Type.Method"] {
        assert!(help.contains(text), "{help}");
    }
}

#[test]
fn tminus_cli_outputs_and_rejections() {
    let bin = env!("CARGO_BIN_EXE_tminus");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let pid = std::process::id();
    let scratch = std::env::temp_dir().join(format!("tminus-{pid}.json"));
    let json_out = std::env::temp_dir().join(format!("tminus-report-{pid}.json"));

    // v3 can omit the evaluation of a panic argument and interface method counts.
    let mut stale: serde_json::Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    stale["version"] = 3.into();
    stale["types"]
        .as_array_mut()
        .unwrap()
        .push(serde_json::json!({
            "kind": "interface", "open": true, "methods": [], "implementors": []
        }));
    fs::write(&scratch, stale.to_string()).unwrap();
    let rejected = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(rejected.status.code(), Some(1));
    let reason = String::from_utf8_lossy(&rejected.stdout);
    assert!(
        reason.contains("unsupported IR version 3") && reason.contains("tminus-lower"),
        "{reason}"
    );

    let old = QUOTIENT_GOLDEN.replace("\"version\": 5", "\"version\": 4");
    assert!(matches!(
        tminus_ir::parse_program(old.as_bytes()),
        Err(tminus_ir::IrError::UnsupportedVersion(4))
    ));

    // Reject program with no specs.
    let empty_prog = r#"{"version":5,"files":[],"types":[],"funcs":[{"name":"global_init","params":null,"results":null,"locals":null,"values":null,"labels":0,"body":null}],"globals":null,"global_init":0,"init_funcs":null,"specs":[]}"#;
    fs::write(&scratch, empty_prog).unwrap();
    let empty = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(empty.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&empty.stdout).contains("program contains no specs"));

    // Reject duplicate spec IDs.
    let mut duplicate: serde_json::Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    duplicate["specs"][1]["id"] = duplicate["specs"][0]["id"].clone();
    fs::write(&scratch, duplicate.to_string()).unwrap();
    let dup = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(dup.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&dup.stdout).contains("duplicate spec id Quotient_d3_is_4"));

    // File input bypasses the Go IR checker.
    let mut cyclic: serde_json::Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    let types = cyclic["types"].as_array_mut().unwrap();
    let id = types.len();
    types.push(
        serde_json::json!({"kind":"interface", "open":false, "method_count":0, "methods":[], "implementors":[id]}),
    );
    fs::write(&scratch, cyclic.to_string()).unwrap();
    let rejected = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(rejected.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rejected.stdout).contains(&format!(
        "invalid IR: types[{id}].implementors[0]: type {id} must be concrete"
    )));

    // A solver diagnostic reaches Markdown and the structured report.
    let invalid = QUOTIENT_GOLDEN.replacen("(= post_r 4)", "(= post_r unknown_result)", 1);
    fs::write(&scratch, invalid).unwrap();
    let failed = Command::new(bin)
        .arg("--json")
        .arg(&json_out)
        .arg(&scratch)
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(1));
    let report: serde_json::Value = serde_json::from_slice(&fs::read(&json_out).unwrap()).unwrap();
    let row = &report[0];
    assert_eq!(row["verdict"], "error");
    assert_eq!(row["error"]["stage"], "solver");
    let reason = row["error"]["message"].as_str().unwrap();
    assert!(reason.contains("unknown_result"), "{reason}");
    assert!(
        String::from_utf8_lossy(&failed.stdout)
            .contains(&format!("**Quotient_d3_is_4**\n\nsolver: {reason}"))
    );

    // The first postcondition fails, but Z3 leaves the second probe quantified.
    let suite = serde_json::json!({
        "package_dir": root.join("testdata/quotient"),
        "specs": [{
            "id": "Undetermined",
            "expect": "sat",
            "postconditions": ["false", "(forall ((x Int)) (= (* x x) x))"]
        }]
    });
    // Lower the suite in place: the spec file becomes the program file.
    fs::write(&scratch, suite.to_string()).unwrap();
    fs::write(&scratch, lower_spec(scratch.to_str().unwrap())).unwrap();
    let failed = Command::new(bin)
        .arg("--json")
        .arg(&json_out)
        .arg(&scratch)
        .output()
        .unwrap();
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&json_out).unwrap()).unwrap();
    assert_eq!(rows[0]["error"]["stage"], "witness");
    assert_eq!(rows[0]["verdict"], "error");
    assert_eq!(failed.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&failed.stdout).contains("| Undetermined | sat | error | error |")
    );
    // `expect: "error"` covers build failures only, so a witness failure still fails.
    let lowered = fs::read_to_string(&scratch).unwrap();
    fs::write(
        &scratch,
        lowered.replacen("\"expect\": \"sat\"", "\"expect\": \"error\"", 1),
    )
    .unwrap();
    let still_failed = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(still_failed.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&still_failed.stdout)
            .contains("| Undetermined | error | error | error |")
    );

    // Fail with exit code 1 on verdict mismatch.
    let flipped = EXCHANGE_GOLDEN.replacen("\"expect\": \"sat\"", "\"expect\": \"unsat\"", 1);
    fs::write(&scratch, flipped).unwrap();
    let mismatch = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(mismatch.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&mismatch.stdout)
            .contains("| Exchange_incorrect | unsat | sat | fail |")
    );

    // A bad input gets one row and verification continues with the selected spec.
    fs::write(&scratch, "invalid").unwrap();
    let mixed = Command::new(bin)
        .args(["--only", "Exchange_correct"])
        .arg(&scratch)
        .arg(root.join("testdata/exchange/exchange.program.golden.json"))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&mixed.stdout);
    assert_eq!(mixed.status.code(), Some(1));
    assert!(text.contains(&format!("| {} | | error | error | |", scratch.display())));
    assert!(text.contains("| Exchange_correct | unsat | unsat | pass |"));
    assert!(!text.contains("Exchange_incorrect"));
    assert!(text.ends_with("1 pass, 0 fail, 0 timeout, 1 error\n"));

    let lower = scratch.with_extension("tminus-lower");
    let build = Command::new("go")
        .current_dir(&root)
        .args(["build", "-o"])
        .arg(&lower)
        .arg("./cmd/tminus-lower")
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let selected = Command::new(bin)
        .env("TMINUS_LOWER", &lower)
        .args(["--only", "Exchange_incorrect"])
        .arg(root.join("testdata/exchange"))
        .output()
        .unwrap();
    fs::remove_file(lower).unwrap();
    assert!(
        selected.status.success(),
        "{}",
        String::from_utf8_lossy(&selected.stdout)
    );
    assert!(
        String::from_utf8_lossy(&selected.stdout).ends_with("1 pass, 0 fail, 0 timeout, 0 error\n")
    );

    // Verify multiple programs from an arbitrary working directory and emit --json report.
    let ok = Command::new(bin)
        .current_dir(std::env::temp_dir())
        .args(["--timeout", "5", "--out"])
        .arg(&scratch)
        .arg("--json")
        .arg(&json_out)
        .arg(root.join("testdata/quotient/quotient.program.golden.json"))
        .arg(root.join("testdata/exchange/exchange.program.golden.json"))
        .output()
        .unwrap();
    assert!(
        ok.status.success(),
        "expected exit 0, got {}: {}",
        ok.status,
        String::from_utf8_lossy(&ok.stderr)
    );

    let stdout = String::from_utf8_lossy(&ok.stdout);
    assert_eq!(fs::read(&scratch).unwrap(), ok.stdout);
    fs::remove_file(&scratch).unwrap();
    assert!(stdout.starts_with(
        "| spec | expect | verdict | result | ms |\n| --- | --- | --- | --- | ---: |\n"
    ));
    assert!(stdout.ends_with("8 pass, 0 fail, 0 timeout, 0 error\n"));
    assert_eq!(
        stdout
            .matches("div_zero at testdata/quotient/quotient.go:6:9")
            .count(),
        1
    );
    assert!(stdout.contains(
        "**Quotient_d0_div_zero**\n\nfailed div_zero at testdata/quotient/quotient.go:6:9"
    ));
    assert!(stdout.contains(
        "**Quotient_d3_is_5**\n\nfailed postcondition: (= post_r 5) (postconditions[0])\n\n    pre_d = 3\n    post_r = 4"
    ));

    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&json_out).unwrap()).unwrap();
    let _ = fs::remove_file(&json_out);
    assert_eq!(rows.len(), 8);
    let row = &rows[3];
    assert_eq!(row["id"], "Quotient_d0_unchecked");
    assert_eq!(row["expect"], "unsat");
    assert_eq!(row["verdict"], "unsat");
    assert_eq!(row["check_safety"], false);
    assert!(row["elapsed_ms"].is_u64());
    assert!(
        row["obligations"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!({
                "kind": "div_zero",
                "path": "testdata/quotient/quotient.go",
                "line": 6,
                "col": 9,
                "included": false
            }))
    );
}

fn suite_report(suite: &str) -> (String, Vec<serde_json::Value>) {
    spec_report(&format!("testdata/{suite}/{suite}.spec.json"))
}

fn spec_report(path: &str) -> (String, Vec<serde_json::Value>) {
    let scratch = std::env::temp_dir().join(format!(
        "tminus-report-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir_all(&scratch).unwrap();
    let lowered = lower_spec(path);
    fs::write(scratch.join("program.json"), lowered).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .args(["--json", "report.json", "program.json"])
        .current_dir(&scratch)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&run.stdout);
    assert_eq!(
        run.status.code(),
        Some(0),
        "{text}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(scratch.join("report.json")).unwrap()).unwrap();
    fs::remove_dir_all(scratch).unwrap();
    (text.into_owned(), rows)
}

#[test]
fn evaluates_panic_payload_and_runs_registered_defers() {
    let (_, rows) = spec_report("testdata/structs/panic_payload.spec.json");
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    for id in [
        "PanicDivide_correct",
        "PanicBump_correct",
        "Unwind",
        "DeferredResult",
    ] {
        assert_eq!(row(id)["verdict"], "unsat", "{id}");
    }
    for (id, kind, name, value) in [
        ("PanicDivide_wrong", "div_zero", "pre_x", "0"),
        ("PanicBump_wrong", "postcondition", "post_m.Inner.X", "7"),
    ] {
        let result = row(id);
        assert_eq!(result["verdict"], "sat", "{id}");
        assert!(
            result["obligations"].as_array().unwrap().iter().any(|ob| {
                ob["included"] == true && ob["kind"] == kind && ob["model"][name] == value
            }),
            "{id}: {result}"
        );
    }
}

#[test]
fn reports_whole_spec_vacuity() {
    let (text, rows) = spec_report("testdata/boundaries/vacuity.spec.json");
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    for (id, verdict) in [
        ("Contradiction_pre", "vacuous"),
        ("Contradiction_contract", "vacuous"),
        ("Dead_branch_contract", "unsat"),
        ("Plain_unsat", "unsat"),
    ] {
        assert_eq!(row(id)["verdict"], verdict, "{id}");
        let noted = text.contains(&format!("**{id}**\n\npremises unsatisfiable"));
        assert_eq!(noted, verdict == "vacuous", "{id}");
    }
}

#[test]
fn reports_assumptions_only_at_executed_call_sites() {
    let (text, rows) = suite_report("boundaries");
    for (id, verdict) in [("External_free", "sat"), ("External_contract", "unsat")] {
        assert!(text.contains(&format!(
            "**{id}**\n\n{verdict} under assumptions\n\nextern example.org/dep.Identity at "
        )));
    }
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    let free = row("External_free");
    assert_eq!(free["verdict"], "sat");
    assert_eq!(free["conditional"], true);
    assert_eq!(free["assumptions"].as_array().unwrap().len(), 1);
    assert_eq!(free["assumptions"][0]["kind"], "extern");
    for r in &rows {
        assert!(r.get("conditional_sat").is_none() && r.get("conditional_unsat").is_none());
    }
    for id in [
        "Inside",
        "Mutual_inside",
        "Skipped_opaque",
        "Concrete_inline",
        "Field_unsat",
    ] {
        assert_eq!(row(id)["assumptions"], serde_json::json!([]), "{id}");
        assert_eq!(row(id)["conditional"], false);
    }
    for (id, kind, target) in [
        ("External_contract", "extern", "example.org/dep.Identity"),
        ("Opaque_contract", "opaque", "Hidden"),
        ("Cut_contract", "recursion_cutoff", "CountDown"),
    ] {
        let r = row(id);
        assert_eq!(r["conditional"], true);
        let sites = r["assumptions"].as_array().unwrap();
        assert_eq!(sites.len(), 2);
        assert_eq!(sites[0]["kind"], kind);
        assert_eq!(sites[0]["target"], target);
        assert!(
            sites[0]["location"]
                .as_str()
                .unwrap()
                .starts_with("calls.go:")
        );
        assert_eq!(sites[1]["location"], sites[0]["location"]);
        assert_eq!(sites[1]["kind"], "contract");
        assert!(sites[1]["predicate"].is_string());
    }
}

#[test]
fn reports_interface_summaries_and_recursion() {
    let (_, rows) = suite_report("interfaces");
    for (id, kind, target) in [
        ("SummaryFree", "interface_summary", "Unknown.Fetch"),
        ("OverCap_wrong", "interface_summary", "Score.Score"),
        ("Walk_cut", "recursion_cutoff", "Leaf.Walk"),
        ("Dispatch1_correct", "implementors", "Node"),
    ] {
        let row = rows.iter().find(|r| r["id"] == id).unwrap();
        assert_eq!(row["conditional"], true);
        let sites = row["assumptions"].as_array().unwrap();
        assert!(
            sites
                .iter()
                .any(|s| s["kind"] == kind && s["target"] == target),
            "{sites:?}"
        );
    }
    let capped: Vec<_> = rows
        .iter()
        .filter(|row| {
            row["assumptions"]
                .as_array()
                .unwrap()
                .iter()
                .any(|a| a["implementor_limit"] == 8)
        })
        .map(|row| row["id"].as_str().unwrap())
        .collect();
    assert_eq!(capped, ["OverCap_correct", "OverCap_wrong"]);
    let basic = rows.iter().find(|r| r["id"] == "Basic1True").unwrap();
    assert_eq!(basic["assumptions"][0]["predicate"], "int, int64, string");
}

#[test]
fn checks_open_membership_and_reachable_interface_payloads() {
    let (_, rows) = spec_report("testdata/interfaces/membership.spec.json");
    for row in rows {
        assert_eq!(row["verdict"], row["expect"], "{}", row["id"]);
        assert_eq!(row["conditional"], false, "{}", row["id"]);
    }
}

#[test]
fn reports_closed_interface_implementors() {
    let (_, rows) = spec_report("testdata/interfaces/world.spec.json");
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    for (id, verdict) in [("Narrow_unsat", "unsat"), ("Narrow_sat", "sat")] {
        let r = row(id);
        assert_eq!(r["verdict"], verdict);
        assert_eq!(r["conditional"], true, "{id}");
        assert_eq!(
            r["assumptions"],
            serde_json::json!([{
                "kind": "implementors", "target": "Node", "predicate": "Low",
                "location": format!("{id}:decls[0]")
            }])
        );
    }
    let concrete = row("Concrete_low");
    assert_eq!(concrete["verdict"], "unsat");
    assert_eq!(concrete["conditional"], false);
    assert_eq!(concrete["assumptions"], serde_json::json!([]));

    let assertion = row("Assert_score");
    assert_eq!(assertion["conditional"], true);
    assert_eq!(
        assertion["assumptions"],
        serde_json::json!([{
            "kind": "implementors", "target": "Score", "predicate": "Low, High",
            "location": "testdata/interfaces/interfaces.go:132:11"
        }])
    );

    let (_, rows) = spec_report("testdata/interfaces/inferred.spec.json");
    let symbolic = rows
        .iter()
        .find(|r| r["id"] == "Inferred_symbolic")
        .unwrap();
    assert_eq!(symbolic["conditional"], true);
    assert_eq!(
        symbolic["assumptions"],
        serde_json::json!([{
            "kind": "inferred_implementors", "target": "Node", "predicate": "*Low, Low",
            "location": "Inferred_symbolic:decls[0]"
        }])
    );
}

#[test]
fn witness_suite_reports_applied_contracts_and_dependent_values() {
    let (_, rows) = suite_report("witness");
    let contract = rows.iter().find(|r| r["id"] == "Contract_model").unwrap();
    let model = &contract["obligations"][0]["model"];
    assert_eq!(model["pre_x"], "7");
    assert!(model.get("pre_unused").is_none());
    let heap = rows.iter().find(|r| r["id"] == "Reachable_heap").unwrap();
    assert!(
        heap["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["model"]["pre_p.Value"].is_string())
    );
    assert_eq!(rows[0]["verdict"], "sat");
    assert_eq!(rows[1]["verdict"], "unsat");
    assert_eq!(
        rows[1]["assumptions"][1]["target"],
        "(example.org/dep.Reader).ReadValue"
    );
    assert_eq!(rows[1]["assumptions"][1]["predicate"], "(= result0 8)");
}

#[test]
fn failing_obligations_report_their_witness() {
    let (text, rows) = suite_report("quotient");
    let post = &rows[1]["obligations"][1];
    assert_eq!(post["kind"], "postcondition");
    assert_eq!(post["spec"], "Quotient_d3_is_5:postconditions[0]");
    let model = &post["model"];
    assert_eq!(model["pre_d"], "3");
    assert_eq!(model["post_r"], "4");
    assert!(text.contains("pre_d = 3"));
    assert!(rows[1]["obligations"][0].get("model").is_none());
    let (_, rows) = suite_report("boundaries");
    let field = rows.iter().find(|r| r["id"] == "Field_sat").unwrap();
    let observed = &field["obligations"][0]["model"];
    assert!(observed["pre_r.Value"].is_string());
    assert_eq!(observed["pre_r.Value"], observed["post_v"]);
    let wrong = rows.iter().find(|r| r["id"] == "External_wrong").unwrap();
    let model = wrong["obligations"][0]["model"].as_object().unwrap();
    assert_eq!(
        model["extern example.org/dep.Identity result0 at calls.go:5:35"],
        "7"
    );
}

fn lower_spec(spec: &str) -> Vec<u8> {
    let lowered = Command::new("go")
        .args(["run", "./cmd/tminus-lower", "-spec", spec])
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .output()
        .unwrap();
    assert!(
        lowered.status.success(),
        "{}",
        String::from_utf8_lossy(&lowered.stderr)
    );
    lowered.stdout
}

#[test]
fn array_and_nil_pointer_witnesses() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let suite = serde_json::json!({
        "package_dir": root.join("testdata/structs"),
        "specs": [{"id":"Fields","decls":[{"name":"m","type":"*Links"}],
            "observe":["m.A","m.Inner.Bytes"], "expect":"sat",
            "preconditions":["(= (select pre_m.Inner.Bytes 0) 39)", "(= (select pre_m.Inner.Bytes 1) 246)"],
            "postconditions":["(or (distinct pre_m.A 0) (= (select pre_m.Inner.Bytes 0) 0))"]}]
    });
    let path = std::env::temp_dir().join(format!("fields-{}.spec.json", std::process::id()));
    let report = path.with_extension("report.json");
    fs::write(&path, suite.to_string()).unwrap();
    for raw in [false, true] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_tminus"));
        if raw {
            cmd.arg("--raw-model");
        }
        let output = cmd
            .current_dir(&root)
            .arg("--json")
            .arg(&report)
            .arg(&path)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success(), "{text}");
        let rows: serde_json::Value = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
        let fields = &rows[0]["obligations"][0]["model"];
        assert_eq!(fields["pre_m.A"], if raw { "0" } else { "nil" });
        let array = fields["pre_m.Inner.Bytes"].as_str().unwrap();
        if raw {
            assert!(array.contains("Array"));
        } else {
            assert_eq!(array, "[39, 246]");
        }
        assert!(text.contains(&format!("pre_m.Inner.Bytes = {array}")));
    }
    fs::remove_file(path).unwrap();
    fs::remove_file(report).unwrap();
}

#[test]
fn slice_witnesses_capture_each_observation() {
    let (text, rows) = spec_report("testdata/structs/slice_view.spec.json");
    let post = rows[0]["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|check| check["kind"] == "postcondition")
        .unwrap();
    let model = &post["model"];
    for (name, value) in [
        ("pre_v.Items", "nil"),
        ("pre_h.View.Items", "nil"),
        ("post_empty", "[]"),
        ("saved_h.View.Items", "[39, -2]"),
        ("post_h.View.Items", "[7, -2]"),
    ] {
        assert_eq!(model[name], value);
        assert!(text.contains(&format!("{name} = {value}")));
    }
    let full = model["post_all"].as_str().unwrap();
    let elements: Vec<_> = full[1..full.len() - 1].split(", ").collect();
    assert_eq!(elements.len(), 33);
    assert_eq!(&elements[1..3], &["39", "-2"]);
    assert_eq!(elements[32], "...");

    let (text, _) = spec_report("testdata/bounds/tail.spec.json");
    assert!(text.contains("post_tail = [0, 9]"), "{text}");
}

#[test]
fn net_http_first_spec_tutorial() {
    let tutorial = include_str!("../../../experiments/net-http/README.md");
    let (_, example) = tutorial.split_once("```json\n").unwrap();
    let (json, _) = example.split_once("\n```").unwrap();
    let path = std::env::temp_dir().join(format!("first-{}.spec.json", std::process::id()));
    fs::write(&path, json).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .env_remove("TMINUS_LOWER")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{text}");
    assert!(text.contains("| NoBody304 | unsat | unsat | pass |"));
    assert!(text.contains("pre_code = 304\n    post_ok = false"));
    let (text, rows) = spec_report("experiments/net-http/status.spec.json");
    assert_eq!(rows.len(), 5);
    assert!(text.contains("post_text = \"\""));
}

#[test]
fn abstract_pointer_error_uses_the_source_call_and_unused_contract_is_an_error() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/witness/diagnostics.spec.json")).unwrap();
    p.specs[0].opaque.push("listPointer".into());
    let checked = p.validate().unwrap();
    let err = vcgen::generate(&checked, 0).unwrap_err().to_string();
    assert!(
        err.contains("lazy.go:46:") && err.contains("listPointer: symbolic pointer result"),
        "{err}"
    );
    let mut p = checked.into_inner();
    let id = tminus_ir::ir::ContractId(p.contract_targets.len() as u32);
    p.contract_targets.push("listPointer".into());
    p.specs[1].contracts.insert(
        id,
        vec![tminus_ir::ir::Predicate {
            text: "true".into(),
            symbols: Default::default(),
            literals: vec![],
        }],
    );
    let checked = p.validate().unwrap();
    let err = vcgen::generate(&checked, 1).unwrap_err().to_string();
    assert!(
        err.contains("ReadCount_wrong contracts[listPointer]: no predicate applied"),
        "{err}"
    );
}

#[test]
fn contract_without_a_result_binding_still_counts_as_applied() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/witness/witness.spec.json")).unwrap();
    let index = p
        .specs
        .iter()
        .position(|s| s.id == "Function_contract")
        .unwrap();
    let (&id, predicates) = p.specs[index].contracts.iter_mut().next().unwrap();
    predicates[0].text = "true".into();
    predicates[0].symbols.clear();
    let checked = p.validate().unwrap();
    let vc = vcgen::generate(&checked, index).unwrap();
    assert!(vc.applied_contracts[&id].is_empty());
    assert!(
        vc.call_assumptions
            .iter()
            .any(|a| a.predicate.as_deref() == Some("true")
                && matches!(a.target, tminus_ir::CallTarget::Contract(target) if target == id))
    );
}

#[test]
fn symbolic_interface_payload_rejects_nested_pointers() {
    let (_, rows) = spec_report("testdata/interfaces/holder.spec.json");
    let [holder, pointer] = rows.as_slice() else {
        panic!("unexpected verification report: {rows:?}");
    };
    assert_eq!(holder["id"], "HolderZero_wrong");
    assert_eq!(holder["verdict"], "error");
    assert_eq!(holder["error"]["stage"], "vc");
    let message = holder["error"]["message"].as_str().unwrap();
    for detail in ["unsupported", "HolderZero_wrong:decls[0]", "Holder.P"] {
        assert!(message.contains(detail), "{message}");
    }
    assert_eq!(pointer["id"], "LowPointer_can_be_non_nil");
    assert_eq!(pointer["verdict"], "sat");
    assert_eq!(
        pointer["obligations"][0]["model"]["pre_v"],
        "*Low(non-nil(#1))"
    );
}

#[test]
fn abstract_interface_pointer_error_uses_the_source_call() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/interfaces/abstract.spec.json")).unwrap();
    p.specs[0].opaque.push("linkResult".into());
    let checked = p.validate().unwrap();
    let err = vcgen::generate(&checked, 0).unwrap_err().to_string();
    assert!(
        err.contains("interfaces.go:106:11: opaque linkResult: symbolic pointer result"),
        "{err}"
    );
}

#[test]
fn shared_dispatch_preserves_call_sites_and_requires_a_selected_method() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/interfaces/interfaces.spec.json")).unwrap();
    let index = p
        .specs
        .iter()
        .position(|s| s.id == "Depth_correct")
        .unwrap();
    p.specs[index].opaque.push("Low.Score".into());
    let checked = p.validate().unwrap();
    let vc = vcgen::generate(&checked, index).unwrap();
    let score = vc
        .call_assumptions
        .iter()
        .find(|a| matches!(&a.target, tminus_ir::CallTarget::Named(name) if name == "Low.Score"))
        .unwrap();
    assert_eq!(score.origin.span.unwrap().line, 36);
    let mut p = checked.into_inner();
    for ty in &mut p.types {
        if let tminus_ir::ir::Type::Interface { methods, .. } = ty {
            methods.clear();
        }
    }
    let checked = p.validate().unwrap();
    let err = vcgen::generate(&checked, index).unwrap_err();
    assert!(
        matches!(err, vcgen::VcError::Ir(tminus_ir::IrError::InvalidIr(ref reason)) if reason.contains("unknown interface method")),
        "{err}"
    );
}

#[test]
fn declaration_model_ignores_assignment_location_label() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/witness/witness.spec.json")).unwrap();
    let index = p.specs.iter().position(|s| s.id == "Summary_free").unwrap();
    let harness = p.specs[index].harness.index();
    for stmt in &mut p.funcs[harness].body {
        if let tminus_ir::ir::Stmt::Assign { origin, .. } = stmt {
            origin.spec.as_mut().unwrap().field = "input".into();
        }
    }
    let checked = p.validate().unwrap();
    let vc = vcgen::generate(&checked, index).unwrap();
    assert!(vc.model_values.iter().any(|v| v.name == "pre_r (type tag)"));
}

#[test]
fn model_probes_are_looked_up_by_declaration() {
    let p = tminus_ir::parse_program(QUOTIENT_GOLDEN.as_bytes()).unwrap();
    let spec = &p.specs[1];
    let mut vc = vcgen::generate(&p, 1).unwrap();
    vc.smt_defs
        .push("(define-fun |$witness.0| () Int 37)".into());
    let mut query = smtenc::encode(
        &vc,
        smtenc::EncoderConfig {
            check_safety: spec.check_safety,
        },
    )
    .unwrap();
    query.body.push_str("(assert (= |$witness.0| 37))");
    let solve =
        |q: &smtenc::SmtQuery| runner::run(q, spec.expect, std::time::Duration::from_secs(5));
    let outcome = solve(&query);
    assert_eq!(outcome.verdict, runner::Verdict::Sat);
    assert_eq!(outcome.models[&tminus_ir::ObligationId(1)]["post_r"], "4");

    let holds = query.witnesses[1].holds;
    query.probes[holds.index()] = "missing_probe".into();
    let outcome = solve(&query);
    assert_eq!(outcome.verdict, runner::Verdict::Sat);
    assert_eq!(
        outcome.witness_error,
        Some(format!(
            "spec {}: missing model declaration missing_probe",
            spec.id
        ))
    );
    assert!(outcome.models.is_empty());
}

#[test]
fn safety_scan_keeps_a_model_when_the_remaining_goal_is_unknown() {
    use smtenc::{EncoderConfig, ProbeId, SmtQuery, Witness};
    use tminus_ir::{ObligationId, ir::Expect};

    let mut query = SmtQuery {
        spec: "partial".into(),
        logic: "ALL".into(),
        body: "(declare-const x Real)(declare-const a Bool)(declare-const b Bool)
               (assert (= a (not b)))(assert (=> a (= (^ 2.0 x) 3.0)))"
            .into(),
        // Start with the easy violation. The remaining goal forces real exponentiation.
        goal: "(assert (not a))".into(),
        probes: vec!["a".into(), "b".into()],
        witnesses: (0..2)
            .map(|i| Witness {
                unsupported: false,
                obligation: ObligationId(i as u32),
                holds: ProbeId(i),
                values: vec![],
            })
            .collect(),
        replay: None,
        string_literals: vec![],
        assumptions: vec![],
        raws: vec![],
        config: EncoderConfig::default(),
    };
    let outcome = runner::run_safety_scan(
        &query,
        Expect::Unsat,
        std::time::Duration::from_secs(5),
        None,
    );
    assert_eq!(outcome.verdict, runner::Verdict::Sat);
    assert!(outcome.models.contains_key(&ObligationId(0)));
    assert!(
        outcome
            .solver_note
            .unwrap()
            .contains("unchecked after unknown")
    );

    query.witnesses[1].unsupported = true;
    let outcome = runner::run_safety_scan(
        &query,
        Expect::Unsat,
        std::time::Duration::from_secs(5),
        None,
    );
    assert_eq!(outcome.verdict, runner::Verdict::Sat);
    assert!(outcome.models.contains_key(&ObligationId(0)));
    assert!(outcome.solver_note.is_none());
}

#[test]
fn go_harness_verdicts_and_witnesses() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tminus"))
            .arg("test")
            .args(args)
            .current_dir(&root)
            .output()
            .unwrap()
    };
    let quotient = run(&[
        "testdata/quotient",
        "internal/spec",
        "testdata/quotient/...",
    ]);
    assert!(quotient.status.success());
    let report = String::from_utf8(quotient.stdout).unwrap();
    for expected in [
        "| VerifyCasesPresentTransition | unsat | unsat | pass |",
        "| VerifyQuotient | unsat | unsat | pass |",
        "| VerifyWrongQuotient | sat | sat | pass |",
        "| VerifyDivisor | sat | sat | pass |",
        "failed assertion at testdata/quotient/quotient_tminus_test.go:15:15\n\n    input d = 3\n    r = 4",
        "failed div_zero at testdata/quotient/quotient.go:6:9\n\n    input d = 0",
    ] {
        assert!(report.contains(expected), "{report}");
    }
    for (package, spec) in [
        ("testdata/structs", "VerifyInputDistinctFromLocal"),
        ("testdata/structs", "VerifySharedInputs"),
        ("internal/ir", "VerifyRootFieldChain"),
        ("internal/ir", "VerifyIntTypeEquality"),
        ("internal/ir", "VerifyBitsSignature"),
        (
            "internal/ir",
            "VerifyOriginEmbeddedPromotionAndSpanAliasing",
        ),
        ("internal/ircheck", "VerifyGenericRange"),
        ("internal/ircheck", "VerifyImportedExpect"),
        ("internal/spec", "VerifyCasesPresentTransition"),
    ] {
        let check = run(&[package, "--only", spec]);
        assert!(
            check.status.success(),
            "{}",
            String::from_utf8_lossy(&check.stdout)
        );
    }
    let diagnostics = run(&["testdata/quotient/testdata/diagnostics"]);
    assert_eq!(diagnostics.status.code(), Some(1));
    let report = String::from_utf8(diagnostics.stdout).unwrap();
    for expected in [
        "| VerifyContradiction | unsat | vacuous | fail |",
        "| VerifyUnsupported | | error | error |",
        "Go harness requires a modeled body for strconv.Itoa",
    ] {
        assert!(report.contains(expected), "{report}");
    }
    assert!(
        run(&["testdata/structs", "--only", "VerifySetTwice"])
            .status
            .success()
    );
    let negative = run(&["testdata/structs", "--only", "VerifySetFieldWrong"]);
    assert!(negative.status.success());
    let report = String::from_utf8(negative.stdout).unwrap();
    assert!(
        report.contains("| VerifySetFieldWrong | sat | sat | pass |"),
        "{report}"
    );
    assert!(report.contains("failed assertion"), "{report}");
    assert!(
        !run(&["testdata/structs", "--only", "Missing"])
            .status
            .success()
    );
}

#[test]
fn ir_drift_compares_the_reachable_program_across_reports() {
    use serde_json::{Value, json};

    let dir = std::env::temp_dir().join(format!("tminus-ir-drift-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let program = dir.join("program.json");
    let baseline = dir.join("baseline.json");
    let current = dir.join("current.json");
    let run = |compare: bool| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_tminus"));
        if compare {
            cmd.arg("--baseline").arg(&baseline);
        }
        let out = cmd
            .arg("--only")
            .arg("Quotient_d3_is_4")
            .arg("--json")
            .arg(&current)
            .arg(&program)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let rows: Value = serde_json::from_slice(&fs::read(&current).unwrap()).unwrap();
        (rows[0].clone(), String::from_utf8(out.stdout).unwrap())
    };

    let mut ir: Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    fs::write(&program, ir.to_string()).unwrap();
    let (original, _) = run(false);
    let hash = &original["ir_hash"];
    assert_eq!(hash.as_str().unwrap().len(), 64);
    fs::copy(&current, &baseline).unwrap();

    // Move the callee behind the harnesses and change another case.
    let funcs = ir["funcs"].as_array_mut().unwrap();
    let mut quotient = funcs.remove(1);
    quotient["span"]["line"] = json!(90);
    quotient["hash"] = json!("formatted declaration changed");
    let new_id = funcs.len();
    funcs.push(quotient);
    for spec in ir["specs"].as_array_mut().unwrap() {
        spec["harness"] = json!(spec["harness"].as_u64().unwrap() - 1);
    }
    for func in ir["funcs"].as_array_mut().unwrap() {
        for stmt in func["body"].as_array_mut().into_iter().flatten() {
            if stmt["kind"] == "call" {
                stmt["callee"]["func"] = json!(new_id);
            }
        }
    }
    ir["funcs"][2]["body"] = json!([]);
    fs::write(&program, ir.to_string()).unwrap();
    let (moved, md) = run(true);
    assert_eq!(&moved["ir_hash"], hash);
    assert!(moved.get("ir_drift").is_none());
    assert!(!md.contains("covered code changed"));

    // 13 / 3 still proves the claim, but the callee's lowered operation changed.
    let body = ir["funcs"][new_id]["body"].as_array_mut().unwrap();
    let div = body.iter_mut().find(|s| s["op"] == "quo").unwrap();
    div["args"][0]["int"] = json!("13");
    fs::write(&program, ir.to_string()).unwrap();
    let (changed, md) = run(true);
    assert_ne!(&changed["ir_hash"], hash);
    assert_eq!(&changed["ir_drift"]["previous_hash"], hash);
    assert!(md.contains("covered code changed, verdict unchanged"));

    let mut legacy = original;
    legacy.as_object_mut().unwrap().remove("ir_hash");
    fs::write(&baseline, json!([legacy]).to_string()).unwrap();
    assert!(run(true).0.get("ir_drift").is_none());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn field_input_reachability() {
    let report = std::env::temp_dir().join(format!("tminus-field-{}.json", std::process::id()));
    for (command, id, verdict, conditional) in [
        ("scan", "MixedBlank", "unsat", false),
        ("test", "VerifyTwoBlanks", "sat", false),
        ("scan", "PrivateSibling", "sat", true),
        ("test", "VerifyPrivateProof", "unsat", true),
        ("test", "VerifyFail", "sat", false),
    ] {
        let out = cli(&[
            command,
            "testdata/safety",
            "--only",
            id,
            "--json",
            report.to_str().unwrap(),
        ]);
        let rows: serde_json::Value = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
        let row = &rows[0];
        assert_eq!(row["verdict"], verdict, "{id}: {row}, {out:?}");
        assert_eq!(row["conditional"], conditional, "{id}: {row}");
        assert!(!row.to_string().contains("input h._"), "{id}: {row}");
        if conditional {
            assert!(
                row["assumptions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|a| a["kind"] == "public_api_reachability" && a["target"] == "h.armed"),
                "{row}"
            );
        }
    }
    fs::remove_file(report).unwrap();
}

#[test]
fn safety_scan_reports_each_reachable_failure_and_keeps_unsupported_rows() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let report = std::env::temp_dir().join(format!("tminus-scan-{}.json", std::process::id()));
    let run = |extra: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_tminus"))
            .current_dir(&root)
            .args(["scan", "testdata/safety", "--json"])
            .arg(&report)
            .args(extra)
            .output()
            .unwrap()
    };
    let out = run(&[]);
    assert_eq!(out.status.code(), Some(1));
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    let md = String::from_utf8(out.stdout).unwrap();
    assert!(md.contains("| result | obligations | ms |"), "{md}");
    assert!(md.contains("| Ignore | unsat | unsat | pass | 0 |"), "{md}");
    assert!(md.contains("| Branch | unsat | sat | fail | 2 |"), "{md}");
    assert!(md.contains("| Unsupported | | error | error | - |"), "{md}");
    assert!(!rows.iter().any(|r| r["id"] == "hidden.Ignore"));
    assert_eq!(row("Unnamed")["verdict"], "unsat");
    let model = &row("Divide")["obligations"][0]["model"];
    assert_eq!(model["input d"], "0");
    assert!(model.get("input arg0").is_none());
    let branch = row("Branch")["obligations"].as_array().unwrap();
    assert_eq!(branch.len(), 2);
    assert_eq!(branch[0]["kind"], "no_panic");
    assert_eq!(branch[0]["model"]["input x"], "7");
    assert_eq!(branch[1]["kind"], "div_zero");
    assert_eq!(branch[1]["model"]["input x"], "0");
    let read = &row("Cell.Read")["obligations"][0];
    assert_eq!(read["model"]["input c"], "nil");
    assert_eq!(read["path"], "testdata/safety/safety.go");
    let read = &row("ReadField")["obligations"][0];
    assert_eq!(row("ReadField")["verdict"], "sat", "{}", row("ReadField"));
    assert_eq!(read["kind"], "nil_deref");
    assert_eq!(read["path"], "testdata/safety/safety.go");
    assert_eq!(read["line"], 55);
    assert_eq!(read["col"], 39);
    assert_eq!(read["model"]["input h.P"], "nil");
    assert!(read["model"].get("*input h.P.X").is_none());
    for id in ["GuardedField", "ArrayField", "SliceField"] {
        assert_eq!(row(id)["verdict"], "unsat", "{}", row(id));
    }
    let failure = |id| {
        row(id)["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|o| o["kind"] == "no_panic")
            .unwrap()
    };
    assert_eq!(row("FieldSeven")["verdict"], "sat");
    assert_eq!(row("FieldSeven")["conditional"], false);
    let seven = &failure("FieldSeven")["model"];
    assert!(
        seven["input h.P"]
            .as_str()
            .unwrap()
            .starts_with("non-nil(#")
    );
    assert_eq!(seven["*input h.P.X"], "7");
    let shared = &failure("FieldAlias")["model"];
    assert_ne!(shared["input p"].as_str().unwrap(), "nil");
    assert_eq!(shared["input h.A"], shared["input p"]);
    assert_eq!(shared["input h.B"], shared["input p"]);
    for (id, reason) in [
        ("FieldSlice", "may alias slice input"),
        (
            "FieldInterior",
            "may overlap unmodeled storage of package variable fieldGlobal",
        ),
        (
            "SecondField",
            "field P has unsupported type *safety.Cell (second pointer level in symbolic input is unsupported)",
        ),
        (
            "RecursiveField",
            "field Head.Next has unsupported type *safety.node (second pointer level in symbolic input is unsupported)",
        ),
    ] {
        assert!(
            row(id)["error"]["message"]
                .as_str()
                .unwrap()
                .contains(reason),
            "{}",
            row(id)
        );
    }
    assert_eq!(row("PrivateField")["verdict"], "sat");
    assert_eq!(row("PrivateField")["conditional"], true);
    assert!(md.contains("public_api_reachability h.hidden.P"));
    let proof = cli(&["test", "testdata/safety", "--only", "VerifyField"]);
    assert!(proof.status.success());
    assert!(
        String::from_utf8_lossy(&proof.stdout).contains("*input h.P.X = 7"),
        "{}",
        String::from_utf8_lossy(&proof.stdout)
    );
    let alias = row("Aliases")["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|o| o["kind"] == "no_panic")
        .unwrap();
    assert_eq!(alias["model"]["*input a"], "4");
    assert_eq!(alias["model"]["input a"], alias["model"]["input b"]);
    assert_eq!(row("WithPremise")["verdict"], "unsat");
    let empty = &row("EmptySliceIndex")["obligations"][0];
    assert_eq!(empty["kind"], "bounds");
    assert!(empty["model"].is_object());
    assert!(
        row("Unsupported")["error"]["message"]
            .as_str()
            .unwrap()
            .contains("unsupported symbolic input")
    );
    assert!(
        row("Overlap")["error"]["message"]
            .as_str()
            .unwrap()
            .contains("symbolic pointer inputs c and p must point to the same scalar type")
    );
    assert!(run(&["--only", "WithPremise"]).status.success());
    assert!(!run(&["--only", "Missing"]).status.success());
    fs::remove_file(report).unwrap();
}

#[test]
fn go_harness_concrete_playback_reproduces_sat_witnesses() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let report = std::env::temp_dir().join(format!("tminus-playback-{}.json", std::process::id()));
    let out = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .current_dir(&root)
        .args(["test", "testdata/quotient", "--playback", "--json"])
        .arg(&report)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    let wrong = &row("VerifyWrongQuotient")["playback"];
    assert_eq!(wrong["status"], "reproduced");
    assert!(
        wrong["detail"]
            .as_str()
            .unwrap()
            .contains("tm.Assert: claim is false")
    );
    let div = &row("VerifyDivisor")["playback"];
    assert_eq!(div["status"], "reproduced");
    assert!(
        div["detail"]
            .as_str()
            .unwrap()
            .contains("integer divide by zero")
    );
    assert!(row("VerifyQuotient").get("playback").is_none());
    fs::remove_file(report).unwrap();
}

#[test]
fn loop_exhaustion_stops_only_the_truncated_paths() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = root.join(format!("target/loop-fuel-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("count.go"),
        r#"package count
func count(stop bool) int {
    n := 0
    for i := 0; i < 2; i++ {
        for j := 0; j < 2; j++ {
            if stop { break }
            n++
            continue
        }
        if stop { goto done }
        panic(n)
    }
done:
    return n
}
"#,
    )
    .unwrap();
    fs::write(
        dir.join("count_tminus_test.go"),
        r#"package count
import "github.com/notJoon/tminus/tm"
func VerifyExhausted() {
    tm.Expect("sat")
    n := 0
    for i := 0; i <= 34; i++ { n++ }
    tm.Assert(n == 35)
}
func VerifyWithinFuel() {
    tm.Expect("sat")
    tm.LoopFuel(2)
    n := 0
    for i := 0; i < 2; i++ { n++ }
    tm.Assert(n == 1)
}
func VerifyCaller(stop bool) {
    tm.Expect("sat")
    tm.LoopFuel(1)
    n := count(stop)
    tm.Assert(stop && n == 0)
}
func VerifyBreak() {
    tm.Expect("sat")
    tm.LoopFuel(1)
    n := count(true)
    tm.Assert(n != 0)
}
"#,
    )
    .unwrap();
    let report = dir.join("report.json");
    let output = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .current_dir(&root)
        .arg("test")
        .arg(&dir)
        .arg("--json")
        .arg(&report)
        .output()
        .unwrap();
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    for (id, expected) in [
        ("VerifyExhausted", vec!["loop_exhaustion"]),
        ("VerifyWithinFuel", vec!["postcondition"]),
        ("VerifyCaller", vec!["loop_exhaustion"]),
        ("VerifyBreak", vec!["postcondition"]),
    ] {
        let row = rows.iter().find(|r| r["id"] == id).unwrap();
        let failed: Vec<_> = row["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|ob| ob["model"].is_object())
            .map(|ob| ob["kind"].as_str().unwrap())
            .collect();
        assert_eq!(failed, expected, "{id}");
    }
}

struct TempDirGuard(std::path::PathBuf);

impl TempDirGuard {
    fn temporary(name: &str) -> Self {
        Self::create(std::env::temp_dir().join(format!("tminus-{name}-{}", std::process::id())))
    }

    fn create(path: std::path::PathBuf) -> Self {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn invalid_bits_carry_results_are_arbitrary_within_bounds() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = TempDirGuard::create(root.join(format!("target/bits-range-{}", std::process::id())));
    let max = u64::MAX;
    let specs: Vec<_> = [("Add", max), ("Sub", 0)].into_iter().map(|(call, x)| {
        serde_json::json!({
            "decls": [{"name":"x","type":"uint64"},{"name":"y","type":"uint64"},{"name":"c","type":"uint64"}],
            "steps": [{"call":call,"args":["x","y","c"],"returns":["word","flag"]}],
            "cases": [
                {"id":format!("{call}Range"),"check_safety":false,"preconditions":["(= pre_c 2)"],
                 "postconditions":[format!("(and (<= 0 post_word {max}) (<= 0 post_flag 1))")],"expect":"unsat"},
                {"id":format!("{call}Choice"),"check_safety":false,
                 "preconditions":[format!("(= pre_x {x})"),format!("(= pre_y {max})"),"(= pre_c 2)"],
                 "postconditions":["(not (and (= post_word 42) (= post_flag 0)))"],"expect":"sat"}
            ]
        })
    }).collect();
    let path = dir.0.join("range.spec.json");
    fs::write(&path, serde_json::json!({
        "package_dir":root.join("internal/semantics/callsbits"),"files":["calls.go"],"specs":specs
    }).to_string()).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .arg(path)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
}

#[test]
fn invalid_bits_carry_playback_prefers_replayable_failures() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let guard =
        TempDirGuard::create(root.join(format!("target/bits-carry-{}", std::process::id())));
    let dir = &guard.0;
    fs::write(dir.join("carry.go"), "package carry\n").unwrap();
    fs::write(
        dir.join("carry_tminus_test.go"),
        r#"package carry
import (
    "math/bits"
    "github.com/notJoon/tminus/tm"
)
func VerifyCarry(c uint64) {
    tm.Expect("sat")
    tm.Assume(c == 2)
    bits.Add64(0, 0, c)
    tm.Assert(true)
}
func VerifyCarryDiv(c, d uint64) {
    tm.Expect("sat")
    tm.Assume(c == 2 && d == 0)
    bits.Add64(0, 0, c)
    tm.Assert(1/d == 0)
}
func VerifyCarryAssert(c uint64) {
    tm.Expect("sat")
    tm.Assume(c == 2)
    bits.Add64(0, 0, c)
    tm.Assert(false)
}
"#,
    )
    .unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .current_dir(&root)
        .arg("test")
        .arg(dir.strip_prefix(&root).unwrap())
        .arg("--playback")
        .output()
        .unwrap();
    let report = String::from_utf8(run.stdout).unwrap();
    assert!(run.status.success(), "{report}");
    for expected in [
        "failed bits_carry at ",
        "failed assertion at ",
        "failed div_zero at ",
        "playback (reproduced): VerifyCarryDiv(2, 0) -> runtime error: integer divide by zero",
        "playback (reproduced): VerifyCarryAssert(2)",
        "playback (skipped): bits_carry violates a math/bits precondition; Go does not panic",
    ] {
        assert!(report.contains(expected), "missing {expected}\n{report}");
    }
}

#[test]
fn playback_preserves_files_and_replays_only_concrete_inputs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    fs::create_dir_all(root.join("target")).unwrap();
    let dir = root.join(format!("target/playback-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let existing = dir.join("z_tminus_playback_tmp_test.go");
    let sentinel = r#"package sample
import (
    "os"
    "path/filepath"
    "testing"
)
func TestMain(m *testing.M) {
    if files, _ := filepath.Glob("_tminus_playback_*"); len(files) > 0 {
        os.Exit(1)
    }
    switch os.Getenv("TMINUS_TEST_REPLAY") {
    case "spurious": os.Exit(0)
    case "error": os.Exit(1)
    }
    os.Exit(m.Run())
}
"#;
    fs::write(&existing, sentinel).unwrap();
    fs::write(
        dir.join("sample.go"),
        r#"package sample
import "github.com/notJoon/tminus/tm"
func helper() { tm.Assume(false) }
func longLoop() { for i := 0; i < 10000; i++ {} }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("sample_tminus_test.go"),
        r#"package sample
import (
    "errors"
    "fmt"
    "path/filepath"
    "github.com/notJoon/tminus/tm"
)
type pair struct { a,b int }
func isValue[T any](v any) bool {
    _, ok := v.(T)
    return ok
}
func VerifyBox(a [2]int) {
    var v any = a
    tm.Assert(isValue[[2]int](v))
    tm.Assert(!isValue[pair](v))
}
func VerifyComposite(p pair, q *pair, a [2]int) {
    tm.LoopFuel(2)
    bad := min(p.a, p.b) < 0
    tm.Assume(!bad && max(p.a, p.b) <= 10)
    tmp := [2]int{p.a, p.b}
    for i := 0; i < 2; i++ {
        tm.Assert(tmp[i] >= 0 && tmp[i] <= 10)
        a[i] = tmp[i]
    }
    if q != nil {
        q.a = a[0]
        tm.Assert(q.a == p.a)
    }
    tm.Assert(a == tmp)
}
func VerifyEmpty() {
    tm.Expect("vacuous")
    tm.Assume(false)
    tm.Assert(false)
}
func VerifyErrors(n int) {
    err := errors.New("failure")
    wrapped := fmt.Errorf("item %d: %w", n, err)
    tm.Assert(wrapped != nil)
}
func VerifySuffix(s string) {
    tm.Assert(s+"_test.go"!="")
    tm.Assert(len(s+"!")>0)
}
func VerifyBytes(s string) {
    tm.Expect("sat")
    tm.Assume(len(s)==1)
    tm.Assert(s+string(filepath.Separator)!="\xff"+string(filepath.Separator))
}
func VerifyCompositeFailure(p pair) {
    tm.Expect("sat")
    tm.Assert(p.a != p.b)
}
func VerifyFuel() {
    tm.Expect("sat")
    tm.LoopFuel(1)
    for i:=0;i<2;i++ {}
    tm.Assert(true)
}
func VerifyInput(x int) {
    tm.Expect("sat")
    tm.Assume(x == 1)
    x++
    tm.Assert(x != 2)
}
func VerifyLength(s, t string) {
    tm.Expect("sat")
    tm.Assert(len(s) != 3 || len(t) != 3 || s == t || s == "aaa" || t == "aaa")
}
func VerifyMixedLength(a, b string) {
    tm.Expect("sat")
    tm.Assert(len(a) != 3 || b == "")
}
func VerifyHuge(s string) {
    tm.Expect("sat")
    tm.Assert(len(s) != 1000000000)
}
func VerifyHelper() {
    tm.Expect("sat")
    helper()
    tm.Assert(true)
}
func VerifyLoop() {
    tm.Expect("sat")
    longLoop()
    tm.Assert(true)
}
"#,
    )
    .unwrap();
    let runs = ["first.json", "second.json"].map(|name| {
        let report = dir.join(name);
        let child = Command::new(env!("CARGO_BIN_EXE_tminus"))
            .current_dir(&root)
            .arg("test")
            .arg(dir.strip_prefix(&root).unwrap())
            .args(["--playback", "--json"])
            .arg(&report)
            .stdout(std::process::Stdio::null())
            .spawn()
            .unwrap();
        (child, report)
    });
    let reports = runs.map(|(mut child, path)| {
        let status = child.wait().unwrap();
        let rows: Vec<serde_json::Value> =
            serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        (status, rows)
    });
    for status in ["spurious", "error"] {
        let out = Command::new(env!("CARGO_BIN_EXE_tminus"))
            .current_dir(&root)
            .arg("test")
            .arg(&dir)
            .args(["--playback", "--only", "VerifyInput"])
            .env("TMINUS_TEST_REPLAY", status)
            .output()
            .unwrap();
        let md = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(1), "{md}");
        assert!(md.contains("| VerifyInput | sat | sat | fail |"), "{md}");
        assert!(md.contains(&format!("playback ({status})")), "{md}");
    }
    let preserved = fs::read_to_string(&existing).ok();
    let files = fs::read_dir(&dir).unwrap().count();
    fs::remove_dir_all(dir).unwrap();
    assert_eq!(preserved.as_deref(), Some(sentinel));
    assert_eq!(files, 5);
    for (status, rows) in reports {
        assert!(status.success(), "{rows:?}");
        let playback = |id: &str| &rows.iter().find(|r| r["id"] == id).unwrap()["playback"];
        for id in [
            "VerifyInput",
            "VerifyLength",
            "VerifyMixedLength",
            "VerifyBytes",
            "VerifyHelper",
        ] {
            assert_eq!(playback(id)["status"], "reproduced", "{}", playback(id));
        }
        assert_eq!(playback("VerifyLoop")["status"], "skipped");
        assert_eq!(playback("VerifyCompositeFailure")["status"], "skipped");
        assert_eq!(playback("VerifyFuel")["status"], "skipped");
        assert_eq!(playback("VerifyHuge")["status"], "skipped");
    }
}

#[test]
fn string_abstractions_and_contract_literals() {
    let (_, rows) = spec_report("testdata/strings/concat.spec.json");
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    assert_eq!(row("Symbolic_concat")["conditional"], false);
    assert_eq!(row("Symbolic_concat")["verdict"], "unsat");
    let model = &row("Symbolic_concat_wrong")["obligations"][0]["model"];
    assert_eq!(model["pre_s"], "\"a\"");
    assert_eq!(model["post_v"], "\"ab\"");
    let bounded = row("Bounded_concat");
    assert_eq!(bounded["conditional"], true);
    assert_eq!(bounded["assumptions"][0]["target"], "$str_concat");
    assert_eq!(row("Literal_concat")["conditional"], false);
    assert_eq!(row("Bound_literal")["verdict"], "unsat");
}

#[test]
fn contract_literals_require_lowercase_hex_bytes() {
    let mut program: Program =
        serde_json::from_slice(&lower_spec("testdata/strings/concat.spec.json")).unwrap();
    let index = program
        .specs
        .iter()
        .position(|s| s.id == "Bound_literal")
        .unwrap();
    for hex in ["f", "FF", "zz"] {
        program.specs[index].contracts.values_mut().next().unwrap()[0].literals[0].string_hex =
            hex.into();
        let checked = program.validate().unwrap();
        let error = vcgen::generate(&checked, index).unwrap_err();
        assert!(error.to_string().contains("lowercase hex bytes"));
        program = checked.into_inner();
    }
}

#[cfg(unix)]
#[test]
fn timeout_interrupts_direct_ir_read_and_continues() {
    let fifo = std::env::temp_dir().join(format!("tminus-blocked-{}.json", std::process::id()));
    assert!(
        Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .unwrap()
            .success()
    );
    // Keep the pipe open without supplying any bytes until the timeout or test deadline.
    let writer = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .open(&fifo)
        .unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .args(["--timeout", "1", "--only", "Exchange_correct"])
        .arg(&fifo)
        .arg("testdata/exchange/exchange.program.golden.json")
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() && start.elapsed().as_secs() < 4 {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    drop(writer);
    let output = child.wait_with_output().unwrap();
    fs::remove_file(&fifo).unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(start.elapsed().as_secs() < 4, "{text}");
    assert_eq!(output.status.code(), Some(1));
    assert!(
        text.contains(&format!("| {} | | timeout |", fifo.display())),
        "{text}"
    );
    assert!(
        text.contains("| Exchange_correct | unsat | unsat | pass |"),
        "{text}"
    );
}

#[test]
fn timeout_stops_vc_generation_and_continues_with_the_next_spec() {
    let mut wire: serde_json::Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
    wire["specs"][0]["loop_fuel"] = u32::MAX.into();
    wire["funcs"][harness]["body"] = serde_json::json!([{
        "kind": "loop", "stmt": 0, "head": [], "body": [], "post": [],
        "cond": {"kind": "const", "type": 1, "bool": true}
    }]);
    let dir = std::env::temp_dir();
    let input = dir.join(format!("tminus-slow-{}.json", std::process::id()));
    let report = input.with_extension("report.json");
    let baseline = input.with_extension("baseline.json");
    fs::write(&input, QUOTIENT_GOLDEN).unwrap();
    let status = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .arg("--json")
        .arg(&baseline)
        .arg(&input)
        .output()
        .unwrap()
        .status;
    assert!(status.success());
    let before: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&baseline).unwrap()).unwrap();
    let previous_hash = before[0]["ir_hash"].as_str().unwrap();
    fs::write(&input, wire.to_string()).unwrap();
    let start = std::time::Instant::now();
    let output = Command::new(env!("CARGO_BIN_EXE_tminus"))
        .args(["--timeout", "1", "--baseline"])
        .arg(&baseline)
        .arg("--json")
        .arg(&report)
        .arg(&input)
        .output()
        .unwrap();
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
    fs::remove_file(baseline).unwrap();
    fs::remove_file(input).unwrap();
    fs::remove_file(report).unwrap();
    assert!(start.elapsed().as_secs() < 10);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(rows[0]["verdict"], "timeout", "{rows:?}");
    let md = String::from_utf8(output.stdout).unwrap();
    assert!(
        md.contains("| Quotient_d3_is_4 | unsat | timeout | timeout |"),
        "{md}"
    );
    assert!(
        md.contains("covered code changed, verdict unsat → timeout"),
        "{md}"
    );
    assert_eq!(rows[0]["error"]["message"], "timed out");
    assert_eq!(rows[0]["error"]["stage"], "vc");
    assert!(rows[0].get("generated_obligation_count").is_none());
    let reported = rows[1]["obligations"].as_array().unwrap();
    assert!(!reported.is_empty());
    assert_eq!(rows[1]["generated_obligation_count"], reported.len());
    assert!(
        rows[0]["timeout_stage_started_ms"].as_u64().unwrap()
            <= rows[0]["elapsed_ms"].as_u64().unwrap()
    );
    assert!(
        md.contains("vc: timed out within the --timeout 1s per-spec budget, which also covers discovery and lowering"),
        "{md}"
    );
    let hash = rows[0]["ir_hash"].as_str().unwrap();
    assert_eq!(hash.len(), 64);
    assert_ne!(hash, previous_hash);
    assert_eq!(rows[0]["ir_drift"]["previous_hash"], previous_hash);
    assert_eq!(rows[1]["verdict"], "sat");
}

#[test]
fn zero_size_pointer_identity() {
    let spec = "testdata/structs/zero_size.spec.json";
    let (_, rows) = spec_report(spec);
    assert_eq!(rows[0]["verdict"], "unsat");

    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut suite: serde_json::Value =
        serde_json::from_slice(&fs::read(root.join(spec)).unwrap()).unwrap();
    let predicate = "(distinct post_a post_b)";
    suite["package_dir"] = serde_json::json!(root.join("testdata/structs"));
    suite["specs"][0]["postconditions"][0] = predicate.into();
    let path =
        std::env::temp_dir().join(format!("tminus-zero-size-{}.spec.json", std::process::id()));
    fs::write(&path, suite.to_string()).unwrap();
    let out = Command::new("go")
        .current_dir(&root)
        .args(["run", "./cmd/tminus-lower", "-spec"])
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("pointers to zero-size type"));

    // Direct IR bypasses ircheck. Exercise both the raw binder and Eq.
    let mut wire: serde_json::Value = serde_json::from_slice(&lower_spec(spec)).unwrap();
    let mut raw_wire = wire.clone();
    let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
    let raw = raw_wire["funcs"][harness]["body"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|s| s["kind"] == "raw")
        .unwrap();
    raw["text"] = predicate.into();
    for bind in raw["binds"].as_array_mut().unwrap() {
        bind["referenced"] = (bind["name"] == "post_a" || bind["name"] == "post_b").into();
    }
    let rejected = |wire: &serde_json::Value| {
        let program = tminus_ir::parse_program(wire.to_string().as_bytes()).unwrap();
        assert!(
            matches!(vcgen::generate(&program, 0), Err(vcgen::VcError::Unsupported(msg)) if msg.contains("pointers to zero-size type"))
        );
    };
    rejected(&raw_wire);
    let eq = wire["funcs"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|f| f["name"] == "FreshIsNil")
        .unwrap()["body"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|s| s["op"] == "eq")
        .unwrap();
    eq["args"][1] = eq["args"][0].clone();
    rejected(&wire);
}

#[test]
fn markdown_keeps_parameter_order() {
    let out = cli(&[
        "test",
        "./internal/lower",
        "--only",
        "VerifyBitsDiv64OverflowSat",
    ]);
    let md = String::from_utf8(out.stdout).unwrap();
    assert!(
        md.contains("input hi = 1\n    input lo = 0\n    input div = 1"),
        "{md}"
    );
}

#[test]
fn markdown_counts_unique_scan_sites() {
    let out = cli(&[
        "scan",
        "./internal/semantics/callsbits",
        "--only",
        "LoopGuard",
    ]);
    let md = String::from_utf8(out.stdout).unwrap();
    assert!(
        md.contains("| LoopGuard | unsat | sat | fail | 2 |"),
        "{md}"
    );
}

#[test]
fn markdown_and_json_name_opaque_errors() {
    let dir = TempDirGuard::temporary("opaque-model");
    let path = dir.0.join("report.json");
    let out = cli(&[
        "test",
        "./internal/spec",
        "--only",
        "VerifyCasesPresentDuplicateSat",
        "--json",
        path.to_str().unwrap(),
    ]);
    let rows: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert!(
        rows[0]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["model"]["err"] == "$opaqueError(…)")
    );
    let md = String::from_utf8(out.stdout).unwrap();
    assert!(md.contains("err = $opaqueError(…)"), "{md}");
}

#[test]
fn diagnostics_lower_stage() {
    let run = cli(&[
        "scan",
        "./internal/semantics/controlflow",
        "--only",
        "Write",
    ]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(md.contains("lower: "), "{md}");
}

#[test]
fn diagnostics_scan_function_context() {
    let run = cli(&[
        "scan",
        "./internal/semantics/controlflow",
        "--only",
        "Write",
    ]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(
        md.contains("func Write: internal/semantics/controlflow/controlflow.go:"),
        "{md}"
    );
}

#[test]
fn diagnostics_pointer_reason() {
    let run = cli(&[
        "scan",
        "./internal/semantics/controlflow",
        "--only",
        "Write",
    ]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(
        md.contains("symbolic pointer inputs a and b point to ")
            && md.contains("controlflow.Cell, which is not a scalar type"),
        "{md}"
    );
}

#[test]
fn diagnostics_field_reason() {
    let run = cli(&["scan", "./testdata/boundaries", "--only", "Record.Read"]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(
        md.contains("Scanned 1 of 15 exported functions;")
            && md.contains("field Other has unsupported type")
            && md.contains("write a VerifyXxx Go harness"),
        "{md}"
    );
}

#[test]
fn diagnostics_predicate_source() {
    let dir = TempDirGuard::temporary("predicate-source");
    let ir = QUOTIENT_GOLDEN.replace("(= post_r 4)", "(missing_fn post_r)");
    let path = dir.0.join("program.json");
    fs::write(&path, ir).unwrap();
    let run = cli(&["--only", "Quotient_d3_is_4", path.to_str().unwrap()]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(
        md.contains("postconditions[0]: (missing_fn post_r):") && md.contains("unknown constant"),
        "{md}"
    );
}

#[test]
fn diagnostics_empty_scan() {
    let run = cli(&["scan", "testdata/quotient/testdata/diagnostics"]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(md.contains("lower: no exported functions"), "{md}");
    assert!(
        md.contains("No function could be checked. Scanned 0 exported functions"),
        "{md}"
    );
}

#[test]
fn diagnostics_scan_list_failure() {
    let dir = TempDirGuard::temporary("invalid-scan-package");
    let run = cli(&["scan", dir.0.to_str().unwrap()]);
    let md = String::from_utf8(run.stdout).unwrap();
    assert!(
        md.contains("No function could be checked. Exported functions and methods are scanned;"),
        "{md}"
    );
}

#[test]
fn reachable_unmodeled_call_reports_unsupported() {
    let dir = TempDirGuard::temporary("unsupported");
    let report = dir.0.join("report.json");
    let out = cli(&[
        "test",
        "testdata/unsupported/testdata/diagnostics",
        "--json",
        report.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["verdict"], "error");
    assert_eq!(rows[0]["error"]["stage"], "unsupported");
    assert_eq!(
        rows[0]["error"]["message"],
        "testdata/unsupported/testdata/diagnostics/reachable.go:9:9: unsupported construct reached: Go harness requires a modeled body for (*go/types.Func).Pkg"
    );
}

#[test]
fn symbolic_slice_inputs_in_scan_and_harness() {
    let dir = TempDirGuard::temporary("slice-inputs");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    fs::write(
        dir.0.join("go.mod"),
        format!(
            "module example.org/sliceinputs\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\n\nreplace github.com/notJoon/tminus => {}\n",
            root.display()
        ),
    )
    .unwrap();
    fs::write(
        dir.0.join("slice.go"),
        r#"package sliceinputs

func FirstByte(b []byte) byte {
	return b[0]
}

func SafeFirst(b []byte) byte {
	if len(b) == 0 {
		return 0
	}
	return b[0]
}
"#,
    )
    .unwrap();
    fs::write(
        dir.0.join("slice_tminus_test.go"),
        r#"package sliceinputs

import "github.com/notJoon/tminus/tm"

func VerifySafeFirst(b []byte) {
	tm.Assume(len(b) > 0 && b[0] == 7)
	tm.Assert(SafeFirst(b) == 7)
}
"#,
    )
    .unwrap();
    let scan_report = dir.0.join("scan.json");
    let scan = cli(&[
        "scan",
        "--timeout",
        "2",
        dir.0.to_str().unwrap(),
        "--json",
        scan_report.to_str().unwrap(),
    ]);
    assert_eq!(scan.status.code(), Some(1));
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&scan_report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    assert_eq!(row("SafeFirst")["verdict"], "unsat");
    assert_eq!(row("FirstByte")["verdict"], "sat");
    let witness = &row("FirstByte")["obligations"][0]["model"]["input b"];
    assert!(
        witness == "nil" || witness == "[]",
        "unexpected slice witness: {witness}"
    );

    let test = cli(&["test", dir.0.to_str().unwrap()]);
    assert!(
        test.status.success(),
        "{}",
        String::from_utf8_lossy(&test.stdout)
    );
}

#[test]
fn package_variables_and_global_init() {
    let dir = TempDirGuard::temporary("pkg-vars");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    fs::write(
        dir.0.join("go.mod"),
        format!(
            "module example.org/pkgvars\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\n\nreplace github.com/notJoon/tminus => {}\n",
            root.display()
        ),
    )
    .unwrap();
    fs::write(
        dir.0.join("vars.go"),
        r#"package pkgvars

var table = [4]byte{1: 10, 3: 30}
var counter = 5

func Lookup(i uint8) byte {
	return table[i&3]
}

func Bump(flag bool) int {
	if flag {
		counter += 2
	}
	return counter
}
"#,
    )
    .unwrap();
    fs::write(
        dir.0.join("vars_tminus_test.go"),
        r#"package pkgvars

import "github.com/notJoon/tminus/tm"

func VerifyTableAndCounter(flag bool) {
	tm.Assert(Lookup(0) == 0 && Lookup(1) == 10 && Lookup(3) == 30)
	got := Bump(flag)
	if flag {
		tm.Assert(got == 7)
	} else {
		tm.Assert(got == 5)
	}
}
"#,
    )
    .unwrap();
    let scan_report = dir.0.join("scan.json");
    let scan = cli(&[
        "scan",
        dir.0.to_str().unwrap(),
        "--json",
        scan_report.to_str().unwrap(),
    ]);
    assert_eq!(scan.status.code(), Some(1));
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&scan_report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    assert_eq!(row("Lookup")["verdict"], "unsat");
    assert!(
        row("Bump")["error"]["message"]
            .as_str()
            .unwrap()
            .contains("mutable package variable counter is not supported in scan"),
        "{}",
        row("Bump")
    );
    let test = cli(&["test", dir.0.to_str().unwrap()]);
    assert!(
        test.status.success(),
        "{}",
        String::from_utf8_lossy(&test.stdout)
    );
}

#[test]
fn string_indexing_slicing_and_utf8_range() {
    let dir = TempDirGuard::temporary("string-ops");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    fs::write(
        dir.0.join("go.mod"),
        format!(
            "module example.org/stringops\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\n\nreplace github.com/notJoon/tminus => {}\n",
            root.display()
        ),
    )
    .unwrap();
    fs::write(
        dir.0.join("str.go"),
        r#"package stringops

func FirstByte(s string) byte {
	return s[0]
}

func SafePrefix(s string) byte {
	if len(s) == 0 {
		return 0
	}
	sub := s[0:1]
	return sub[0]
}

func CountRunes(s string) int {
	n := 0
	for range s {
		n++
	}
	return n
}

func SumRunes(s string) int32 {
	var sum int32
	for _, r := range s {
		sum += r
	}
	return sum
}
"#,
    )
    .unwrap();
    fs::write(
        dir.0.join("str_tminus_test.go"),
        r#"package stringops

import "github.com/notJoon/tminus/tm"

func VerifyStringIndexAndSlice(s string) {
	tm.Assume(len(s) >= 2 && s[0] == 'a' && s[1] == 'b')
	sub := s[1:2]
	tm.Assert(len(sub) == 1 && sub[0] == 'b' && SafePrefix(s) == 'a')
}

func VerifyUTF8Range() {
	tm.LoopFuel(8)
	// "aé€😀" = 1 + 2 + 3 + 4 = 10 bytes, 4 runes
	s := "a\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80"
	tm.Assert(CountRunes(s) == 4)
	tm.Assert(SumRunes(s) == 'a'+0xe9+0x20ac+0x1f600)
	// Invalid UTF-8 byte produces U+FFFD and advances by 1
	bad := "\xffa"
	tm.Assert(CountRunes(bad) == 2)
	tm.Assert(SumRunes(bad) == 0xfffd+'a')
}
"#,
    )
    .unwrap();

    let scan_report = dir.0.join("scan.json");
    let scan = cli(&[
        "scan",
        "--timeout",
        "2",
        dir.0.to_str().unwrap(),
        "--json",
        scan_report.to_str().unwrap(),
    ]);
    assert_eq!(scan.status.code(), Some(1));
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&scan_report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    assert_eq!(row("SafePrefix")["verdict"], "unsat");
    assert_eq!(row("FirstByte")["verdict"], "sat");
    assert_eq!(
        row("FirstByte")["obligations"][0]["model"]["input s"],
        "\"\""
    );

    let test = cli(&["test", dir.0.to_str().unwrap()]);
    assert!(
        test.status.success(),
        "{}",
        String::from_utf8_lossy(&test.stdout)
    );
}

#[test]
fn review_soundness_regressions() {
    let dir = TempDirGuard::temporary("review-regressions");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap();
    fs::write(
        dir.0.join("go.mod"),
        format!(
            "module example.org/regressions\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\n\nreplace github.com/notJoon/tminus => {}\n",
            root.display()
        ),
    )
    .unwrap();
    fs::write(
        dir.0.join("reg.go"),
        r#"package regressions

type U uint64

func AliasedSlices(a, b []byte) {
	if len(a) > 0 && len(b) > 0 {
		a[0] = 0
		b[0] = 1
		if a[0] == 1 {
			panic("aliased")
		}
	}
}

func DerefSlicePtr(p *[]byte) byte {
	return (*p)[0]
}

func NamedUint64Index(s string, i U) byte {
	return s[i]
}

var G int
var flag bool

func PointerAliasesGlobal(p *int) {
	G = 0
	if p != nil {
		*p = 1
	}
	if G == 1 {
		panic("global-alias")
	}
}

func MutableFlag() {
	if flag {
		panic("second-call")
	}
	flag = true
}

func AddrOfGlobal() int {
	p := &G
	*p = 42
	return G
}

var idxG int
var arrG [4]int

func changeIdx() int {
	idxG = 1
	return 9
}

func EvalOrderGlobalIndex() {
	arrG[idxG] = changeIdx()
}
"#,
    )
    .unwrap();
    fs::write(
        dir.0.join("reg_tminus_test.go"),
        r#"package regressions

import "github.com/notJoon/tminus/tm"

func VerifyPointerAliasesGlobal(p *int) {
	tm.Expect("sat")
	PointerAliasesGlobal(p)
	tm.Assert(true)
}

func VerifyAddrOfGlobal() {
	tm.Assert(AddrOfGlobal() == 42)
}

func VerifyEvalOrderGlobalIndexRejected() {
	EvalOrderGlobalIndex()
	tm.Assert(true)
}

var destination = []byte{0}
func dropBytes() byte { destination = nil; return 1 }
func VerifySliceAssignmentOrder() {
	destination[0] = dropBytes()
	tm.Assert(true)
}

"#,
    )
    .unwrap();

    // 1. Scan checks: AliasedSlices, DerefSlicePtr, NamedUint64Index, MutableFlag, PointerAliasesGlobal
    let scan_report = dir.0.join("scan.json");
    let scan = cli(&[
        "scan",
        "--timeout",
        "5",
        dir.0.to_str().unwrap(),
        "--json",
        scan_report.to_str().unwrap(),
    ]);
    assert_eq!(scan.status.code(), Some(1));
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&scan_report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();

    // P1 #2: AliasedSlices must find the panic
    assert_eq!(
        row("AliasedSlices")["verdict"],
        "sat",
        "{}",
        row("AliasedSlices")
    );
    // P2 #8: DerefSlicePtr must report nil_deref/bounds, not branch value type error
    assert_eq!(
        row("DerefSlicePtr")["verdict"],
        "sat",
        "{}",
        row("DerefSlicePtr")
    );
    let playback_report = dir.0.join("playback.json");
    cli(&[
        "scan",
        "--playback",
        "--timeout",
        "20",
        dir.0.to_str().unwrap(),
        "--json",
        playback_report.to_str().unwrap(),
    ]);
    let replayed: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&playback_report).unwrap()).unwrap();
    assert_eq!(playback(&replayed, "DerefSlicePtr").0, "reproduced");
    // An unconstrained model can choose windows larger than playback materializes.
    let (status, detail) = playback(&replayed, "AliasedSlices");
    assert!(
        status == "reproduced" || (status == "skipped" && detail.contains("materialized elements")),
        "{status}: {detail}"
    );
    // P2 #10: NamedUint64Index must lower and find bounds violation
    assert_eq!(
        row("NamedUint64Index")["verdict"],
        "sat",
        "{}",
        row("NamedUint64Index")
    );
    // P1 #5: MutableFlag must be rejected in scan
    assert!(
        row("MutableFlag")["error"]["message"]
            .as_str()
            .unwrap()
            .contains("mutable package variable flag is not supported in scan"),
        "{}",
        row("MutableFlag")
    );
    // P1 #4 & #5: PointerAliasesGlobal rejected in scan (exported/mutable G)
    assert!(
        row("PointerAliasesGlobal")["error"]["message"]
            .as_str()
            .unwrap()
            .contains("mutable package variable G is not supported in scan"),
        "{}",
        row("PointerAliasesGlobal")
    );

    // 2. Harness checks: P1 #4 (VerifyPointerAliasesGlobal), P2 #9 (VerifyAddrOfGlobal), P1 #6 (EvalOrderGlobalIndex)
    let test_p1_4 = cli(&[
        "test",
        dir.0.to_str().unwrap(),
        "--only",
        "VerifyPointerAliasesGlobal",
    ]);
    assert!(
        test_p1_4.status.success(),
        "{}",
        String::from_utf8_lossy(&test_p1_4.stdout)
    );
    let test_p2_9 = cli(&[
        "test",
        dir.0.to_str().unwrap(),
        "--only",
        "VerifyAddrOfGlobal",
    ]);
    assert!(
        test_p2_9.status.success(),
        "{}",
        String::from_utf8_lossy(&test_p2_9.stdout)
    );
    for name in [
        "VerifyEvalOrderGlobalIndexRejected",
        "VerifySliceAssignmentOrder",
    ] {
        let out = cli(&["test", dir.0.to_str().unwrap(), "--only", name]);
        assert_eq!(out.status.code(), Some(1));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.contains("unsupported assignment evaluation order"),
            "{stdout}"
        );
    }

    // 3. Separate package for P1 #3 (unused initializer side effect) and P2 #7 (panicking init gates harness)
    let init_dir = TempDirGuard::temporary("init-side-effects");
    fs::write(
        init_dir.0.join("go.mod"),
        format!(
            "module example.org/initfx\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\n\nreplace github.com/notJoon/tminus => {}\n",
            root.display()
        ),
    )
    .unwrap();
    fs::write(
        init_dir.0.join("initfx.go"),
        r#"package initfx

var x int
var unused = setX()

func setX() int {
	x = 3
	return 1
}

func CheckX() {
	if x == 3 {
		panic("initialized")
	}
}
"#,
    )
    .unwrap();
    fs::write(
        init_dir.0.join("initfx_tminus_test.go"),
        r#"package initfx

import "github.com/notJoon/tminus/tm"

func VerifySideEffectInit() {
	tm.Expect("sat")
	CheckX()
	tm.Assert(true)
}
"#,
    )
    .unwrap();
    let test_p1_3 = cli(&["test", init_dir.0.to_str().unwrap()]);
    assert!(
        test_p1_3.status.success(),
        "{}",
        String::from_utf8_lossy(&test_p1_3.stdout)
    );

    let skip_init = init_dir.0.join("skip.spec.json");
    fs::write(&skip_init, r#"{"package_dir":".","files":["initfx.go"],"specs":[{"id":"Effects","skip_init":true,"steps":[{"call":"CheckX"}],"postconditions":["true"],"expect":"sat"}]}"#).unwrap();
    let out = cli(&[skip_init.to_str().unwrap()]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );

    let panic_dir = TempDirGuard::temporary("panic-init");
    fs::write(
        panic_dir.0.join("go.mod"),
        format!(
            "module example.org/panicinit\n\ngo 1.27.0\n\nrequire github.com/notJoon/tminus v0.0.0\n\nreplace github.com/notJoon/tminus => {}\n",
            root.display()
        ),
    )
    .unwrap();
    fs::write(
        panic_dir.0.join("panicinit.go"),
        r#"package panicinit

var _ = failInit()

func failInit() int {
	panic("init-boom")
}

func NeverReached(s []byte) byte {
	return s[0]
}
"#,
    )
    .unwrap();
    let panic_report = panic_dir.0.join("scan.json");
    let panic_scan = cli(&[
        "scan",
        panic_dir.0.to_str().unwrap(),
        "--json",
        panic_report.to_str().unwrap(),
    ]);
    assert_eq!(panic_scan.status.code(), Some(1));
    let prows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(&panic_report).unwrap()).unwrap();
    let obls = prows[0]["obligations"].as_array().unwrap();
    assert_eq!(obls.len(), 1, "expected only init panic, got: {obls:?}");
    assert_eq!(obls[0]["kind"], "no_panic");

    fs::write(
        panic_dir.0.join("panicinit.go"),
        "package panicinit\nvar divisor int\nvar _ = 1/divisor\nfunc Constant() int {return 0}",
    )
    .unwrap();
    let out = cli(&[
        "scan",
        panic_dir.0.to_str().unwrap(),
        "--json",
        panic_report.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(panic_report).unwrap()).unwrap();
    assert_eq!(rows[0]["obligations"][0]["kind"], "div_zero", "{}", rows[0]);

    fs::write(panic_dir.0.join("panicinit.go"), "package panicinit\nvar x int\nvar _ = func() int {x=2; return 1}()\nfunc Constant() int {return 0}\nfunc ReadGlobal() int {return x}").unwrap();
    fs::write(
        panic_dir.0.join("init_tminus_test.go"),
        r#"package panicinit
import "github.com/notJoon/tminus/tm"
func VerifyStateless() { tm.Assert(Constant()==0) }
func VerifyStateful() { tm.Assert(x==0) }
"#,
    )
    .unwrap();
    let report = panic_dir.0.join("entry.json");
    let out = cli(&[
        "test",
        panic_dir.0.to_str().unwrap(),
        "--json",
        report.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
    let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
    assert_eq!(row("VerifyStateless")["verdict"], "unsat");
    assert_eq!(row("VerifyStateless")["conditional"], true);
    assert!(
        row("VerifyStateless")["assumptions"][0]["target"]
            .as_str()
            .unwrap()
            .contains("successful package initialization")
    );
    assert_eq!(row("VerifyStateful")["error"]["stage"], "lower");
    let stateful = cli(&[
        "scan",
        panic_dir.0.to_str().unwrap(),
        "--only",
        "ReadGlobal",
    ]);
    assert_eq!(stateful.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&stateful.stdout).contains("lower:"));
    let out = cli(&[
        "scan",
        panic_dir.0.to_str().unwrap(),
        "--only",
        "Constant",
        "--json",
        report.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
    assert_eq!(rows[0]["verdict"], "unsat");
    assert_eq!(rows[0]["conditional"], true);
    assert!(
        rows[0]["assumptions"][0]["target"]
            .as_str()
            .unwrap()
            .contains("successful package initialization")
    );
}

#[test]
fn symbolic_input_storage_agrees_with_go() {
    let dir = TempDirGuard::temporary("input-storage");
    let report = dir.0.join("results.json");
    let pkg = "internal/semantics/inputstorage";
    for mode in ["scan", "test"] {
        let out = cli(&[mode, pkg, "--json", report.to_str().unwrap()]);
        assert_eq!(
            out.status.success(),
            mode == "test",
            "{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let rows: Vec<serde_json::Value> =
            serde_json::from_slice(&fs::read(&report).unwrap()).unwrap();
        let row = |id: &str| rows.iter().find(|r| r["id"] == id).unwrap();
        if mode == "scan" {
            assert_eq!(row("Window.Offset")["verdict"], "unsat");
            assert_eq!(row("Window.Offset")["receiver_has_unexported_fields"], true);
            assert_eq!(row("Window.Offset")["conditional"], false);
            assert!(
                row("Position.Valid")
                    .get("receiver_has_unexported_fields")
                    .is_none()
            );
            assert!(
                String::from_utf8_lossy(&out.stdout)
                    .contains("Reachability through the public API")
            );
            for name in [
                "ConsistentWindow",
                "DistinctBacking",
                "WordTypes",
                "StatelessAssignment",
            ] {
                assert_eq!(row(name)["verdict"], "unsat", "{}", row(name));
            }
            for name in ["CheckExposed", "CheckBytes"] {
                assert!(
                    row(name)["error"]["message"]
                        .as_str()
                        .unwrap()
                        .contains("mutable package variable"),
                    "{}",
                    row(name)
                );
            }
        } else {
            for name in [
                "VerifyGlobalSlice",
                "VerifyGlobalArray",
                "VerifyGlobalPointee",
            ] {
                assert_eq!(row(name)["verdict"], "sat", "{}", row(name));
                assert_eq!(row(name)["conditional"], false);
            }
            assert_eq!(row("VerifyGlobalWindowBound")["verdict"], "unsat");
            assert_eq!(row("VerifySuffixWindow")["verdict"], "unsat");
            assert_eq!(row("VerifySuffixAlias")["verdict"], "sat");
        }
    }
}

#[test]
fn scan_checks_same_module_import_initialization() {
    let dir = TempDirGuard::temporary("dep-init");
    fs::create_dir(dir.0.join("dep")).unwrap();
    fs::write(
        dir.0.join("go.mod"),
        "module example.org/initorder\n\ngo 1.27\n",
    )
    .unwrap();
    fs::write(
        dir.0.join("dep/dep.go"),
        "package dep\nvar zero int\nvar _ = 1/zero",
    )
    .unwrap();
    fs::write(
        dir.0.join("root.go"),
        "package root\nimport _ \"example.org/initorder/dep\"\nfunc Constant() int {return 1}",
    )
    .unwrap();
    let report = dir.0.join("result.json");
    let out = cli(&[
        "scan",
        dir.0.to_str().unwrap(),
        "--json",
        report.to_str().unwrap(),
    ]);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
    assert_eq!(rows[0]["obligations"][0]["kind"], "div_zero", "{}", rows[0]);
    // The same code behind an export-data boundary must carry its startup premise.
    fs::write(
        dir.0.join("dep/go.mod"),
        "module example.org/initorder/dep\n\ngo 1.27.0\n",
    )
    .unwrap();
    fs::write(dir.0.join("go.mod"), "module example.org/initorder\n\ngo 1.27.0\nrequire example.org/initorder/dep v0.0.0\nreplace example.org/initorder/dep => ./dep\n").unwrap();
    let report = dir.0.join("opaque.json");
    let out = cli(&[
        "scan",
        dir.0.to_str().unwrap(),
        "--json",
        report.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(report).unwrap()).unwrap();
    assert_eq!(rows[0]["conditional"], true);
    assert!(
        rows[0]["assumptions"][0]["target"]
            .as_str()
            .unwrap()
            .contains("example.org/initorder/dep.init")
    );
}

#[test]
fn defer_reads_loop_counter_on_panic_and_normal_exit() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir =
        TempDirGuard::create(root.join(format!("target/defer-counter-{}", std::process::id())));
    fs::write(
        dir.0.join("counter.go"),
        r#"package counter
type Observation struct { Value int }
func Count(p bool, seen *Observation) {
    i := 0
    defer func() { seen.Value = i }()
    for ; i < 3; i++ {
        if p { panic("stop") }
    }
}
"#,
    )
    .unwrap();
    let path = dir.0.join("counter.spec.json");
    fs::write(&path, serde_json::json!({
        "package_dir":".", "files":["counter.go"], "specs":[{
            "decls":[{"name":"p","type":"bool"},{"name":"seen","type":"*Observation"}],
            "steps":[{"call":"Count","args":["p","seen"]}],
            "cases":[
                {"id":"Counter","outcome":"any","observe":["seen.Value"],
                 "postconditions":["(and (= post_panicked pre_p) (= post_seen.Value (ite pre_p 0 3)))"],"expect":"unsat"},
                {"id":"WrongCounter","outcome":"any","observe":["seen.Value"],
                 "postconditions":["(= post_seen.Value (ite pre_p 1 3))"],"expect":"sat"}
            ]
        }]
    }).to_string()).unwrap();
    let (_, rows) = spec_report(path.to_str().unwrap());
    assert_eq!(rows[0]["verdict"], "unsat");
    assert_eq!(rows[1]["verdict"], "sat");
    assert!(
        rows[1]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|ob| ob["kind"] == "postcondition"
                && ob["model"]["pre_p"] == "true"
                && ob["model"]["post_seen.Value"] == "0")
    );
    assert!(
        rows[0]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .all(|ob| ob["kind"] != "loop_exhaustion")
    );
}
