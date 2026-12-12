use std::{fs, path::Path, process::Command};

use vcgen::ir::Program;

const QUOTIENT_GOLDEN: &str =
    include_str!("../../../testdata/quotient/quotient.program.golden.json");
const EXCHANGE_GOLDEN: &str =
    include_str!("../../../testdata/exchange/exchange.program.golden.json");

#[test]
fn tminus_verify_cli_outputs_and_rejections() {
    let bin = env!("CARGO_BIN_EXE_tminus-verify");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let pid = std::process::id();
    let scratch = std::env::temp_dir().join(format!("tminus-verify-{pid}.json"));
    let json_out = std::env::temp_dir().join(format!("tminus-verify-report-{pid}.json"));

    // Reject program with no specs.
    let empty_prog = r#"{"version":3,"files":[],"types":[],"funcs":[{"name":"global_init","params":null,"results":null,"locals":null,"values":null,"labels":0,"body":null}],"globals":null,"global_init":0,"init_funcs":null,"specs":[]}"#;
    fs::write(&scratch, empty_prog).unwrap();
    let empty = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(empty.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&empty.stderr).contains("program contains no specs"));

    // Reject duplicate spec IDs.
    let mut duplicate: serde_json::Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    duplicate["specs"][1]["id"] = duplicate["specs"][0]["id"].clone();
    fs::write(&scratch, duplicate.to_string()).unwrap();
    let dup = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(dup.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&dup.stderr).contains("duplicate spec id Quotient_d3_is_4"));

    // File input bypasses the Go IR checker.
    let mut cyclic: serde_json::Value = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    let types = cyclic["types"].as_array_mut().unwrap();
    let id = types.len();
    types.push(
        serde_json::json!({"kind":"interface", "open":false, "methods":[], "implementors":[id]}),
    );
    fs::write(&scratch, cyclic.to_string()).unwrap();
    let rejected = Command::new(bin).arg(&scratch).output().unwrap();
    assert_eq!(rejected.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rejected.stderr).contains(&format!(
        "invalid IR: types[{id}].implementors[0]: type {id} must be concrete"
    )));

    // A solver diagnostic reaches stderr and the structured report.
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
        String::from_utf8_lossy(&failed.stderr)
            .contains(&format!("Quotient_d3_is_4: solver: {reason}"))
    );

    // Fail with exit code 1 on verdict mismatch.
    let flipped = EXCHANGE_GOLDEN.replacen("\"expect\": \"sat\"", "\"expect\": \"unsat\"", 1);
    fs::write(&scratch, flipped).unwrap();
    let mismatch = Command::new(bin).arg(&scratch).output().unwrap();
    let _ = fs::remove_file(&scratch);
    assert_eq!(mismatch.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&mismatch.stdout)
            .lines()
            .skip(1)
            .any(|line| line.ends_with("fail"))
    );

    // Verify multiple programs from an arbitrary working directory and emit --json report.
    let ok = Command::new(bin)
        .current_dir(std::env::temp_dir())
        .args(["--timeout", "5", "--json"])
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
    for spec in &serde_json::from_str::<Program>(QUOTIENT_GOLDEN)
        .unwrap()
        .specs
    {
        let mut lines = stdout
            .lines()
            .skip_while(|line| line.split_whitespace().next() != Some(&spec.id));
        assert!(lines.next().is_some(), "missing row for {}", spec.id);
        let expected = if spec.check_safety {
            "  div_zero testdata/quotient/quotient.go:6:9"
        } else {
            "  div_zero testdata/quotient/quotient.go:6:9 (excluded)"
        };
        assert_eq!(lines.next(), Some(expected), "{}", spec.id);
    }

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
    let scratch = std::env::temp_dir().join(format!(
        "tminus-{suite}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    fs::create_dir_all(&scratch).unwrap();
    let lowered = lower_spec(&format!("testdata/{suite}/{suite}.spec.json"));
    fs::write(scratch.join("program.json"), lowered).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_tminus-verify"))
        .args(["--json", "report.json", "program.json"])
        .current_dir(&scratch)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&run.stdout);
    assert!(
        run.status.success(),
        "{text}\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let rows: Vec<serde_json::Value> =
        serde_json::from_slice(&fs::read(scratch.join("report.json")).unwrap()).unwrap();
    fs::remove_dir_all(scratch).unwrap();
    (text.into_owned(), rows)
}
#[test]
fn reports_assumptions_only_at_executed_call_sites() {
    let (text, rows) = suite_report("boundaries");
    for (id, verdict) in [("External_free", "sat"), ("External_contract", "unsat")] {
        let mut lines = text
            .lines()
            .skip_while(|line| line.split_whitespace().next() != Some(id));
        assert!(lines.next().is_some(), "{id}");
        assert_eq!(
            lines.next().unwrap().trim(),
            format!("{verdict} under assumptions")
        );
        assert!(
            lines
                .next()
                .unwrap()
                .starts_with("  extern example.org/dep.Identity at ")
        );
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
    let closed = rows
        .iter()
        .find(|r| r["id"] == "Dispatch1_correct")
        .unwrap();
    assert_eq!(closed["conditional"], false);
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
    let model = &rows[1]["obligations"][1]["model"];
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
fn abstract_pointer_error_uses_the_source_call_and_unused_contract_is_an_error() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/witness/diagnostics.spec.json")).unwrap();
    p.specs[0].opaque.push("listPointer".into());
    let err = vcgen::generate(&p, &p.specs[0]).unwrap_err().to_string();
    assert!(
        err.contains("lazy.go:46:") && err.contains("listPointer: symbolic pointer result"),
        "{err}"
    );
    let id = vcgen::ir::ContractId(p.contract_targets.len() as u32);
    p.contract_targets.push("listPointer".into());
    p.specs[1].contracts.insert(
        id,
        vec![vcgen::ir::Predicate {
            text: "true".into(),
            symbols: Default::default(),
        }],
    );
    let err = vcgen::generate(&p, &p.specs[1]).unwrap_err().to_string();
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
    let vc = vcgen::generate(&p, &p.specs[index]).unwrap();
    assert!(vc.applied_contracts[&id].is_empty());
    assert!(
        vc.call_assumptions
            .iter()
            .any(|a| a.predicate.as_deref() == Some("true")
                && matches!(a.target, vcgen::CallTarget::Contract(target) if target == id))
    );
}

#[test]
fn abstract_interface_pointer_error_uses_the_source_call() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/interfaces/abstract.spec.json")).unwrap();
    p.specs[0].opaque.push("linkResult".into());
    let err = vcgen::generate(&p, &p.specs[0]).unwrap_err().to_string();
    assert!(
        err.contains("interfaces.go:106:11: opaque linkResult: symbolic pointer result"),
        "{err}"
    );
}

#[test]
fn shared_dispatch_preserves_call_sites_and_requires_a_selected_method() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/interfaces/interfaces.spec.json")).unwrap();
    let spec = p
        .specs
        .iter_mut()
        .find(|s| s.id == "Depth_correct")
        .unwrap();
    spec.opaque.push("Low.Score".into());
    let spec = p.specs.iter().find(|s| s.id == "Depth_correct").unwrap();
    let vc = vcgen::generate(&p, spec).unwrap();
    let score = vc
        .call_assumptions
        .iter()
        .find(|a| matches!(&a.target, vcgen::CallTarget::Named(name) if name == "Low.Score"))
        .unwrap();
    assert_eq!(score.origin.span.unwrap().line, 36);
    for ty in &mut p.types {
        if let vcgen::ir::Type::Interface { methods, .. } = ty {
            methods.clear();
        }
    }
    let err = vcgen::generate(&p, spec).unwrap_err();
    assert!(
        matches!(err,vcgen::VcError::InvalidIr(ref reason) if reason.contains("unknown interface method")),
        "{err}"
    );
}

#[test]
fn declaration_model_ignores_assignment_location_label() {
    let mut p: Program =
        serde_json::from_slice(&lower_spec("testdata/witness/witness.spec.json")).unwrap();
    let spec = p.specs.iter().find(|s| s.id == "Summary_free").unwrap();
    for stmt in &mut p.funcs[spec.harness.0 as usize].body {
        if let vcgen::ir::Stmt::Assign { origin, .. } = stmt {
            origin.spec.as_mut().unwrap().field = "input".into();
        }
    }
    let vc = vcgen::generate(&p, spec).unwrap();
    assert!(vc.model_values.iter().any(|v| v.name == "pre_r (type tag)"));
}

#[test]
fn model_probes_are_looked_up_by_declaration() {
    let p: Program = serde_json::from_str(QUOTIENT_GOLDEN).unwrap();
    let spec = &p.specs[1];
    let mut vc = vcgen::generate(&p, spec).unwrap();
    vc.smt_defs
        .push("(define-fun |$witness.0| () Int 37)".into());
    let mut query = smtenc::encode(
        &vc,
        smtenc::EncoderConfig {
            use_bounds: false,
            check_safety: spec.check_safety,
        },
    )
    .unwrap();
    query.body.push_str("(assert (= |$witness.0| 37))");
    let solve =
        |q: &smtenc::SmtQuery| runner::run(q, spec.expect, std::time::Duration::from_secs(5));
    let outcome = solve(&query);
    assert_eq!(outcome.verdict, runner::Verdict::Sat);
    assert_eq!(outcome.models[&vcgen::ObligationId(1)]["post_r"], "4");

    let holds = query.witnesses[1].holds;
    query.probes[holds] = "missing_probe".into();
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
