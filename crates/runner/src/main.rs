use runner::report::{BuildError, ReportedAssumption, ReportedObligation, SpecResult};
use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use vcgen::ir::{Expect, File, Program};
use vcgen::{Obligation, ObligationId, ObligationKind, generate};

const DEFAULT_TIMEOUT: Duration = Duration::from_secs(60);

fn main() -> ExitCode {
    match verify() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn verify() -> Result<bool, Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let mut paths = Vec::new();
    let mut json = None;
    let mut timeout = DEFAULT_TIMEOUT;
    while let Some(arg) = args.next() {
        if arg == "--json" {
            json = Some(PathBuf::from(args.next().ok_or("--json requires a path")?));
        } else if arg == "--timeout" {
            let seconds = args
                .next()
                .ok_or("--timeout requires seconds")?
                .to_string_lossy()
                .parse()?;
            if seconds == 0 {
                return Err("--timeout must be positive".into());
            }
            timeout = Duration::from_secs(seconds);
        } else {
            paths.push(PathBuf::from(arg));
        }
    }
    if paths.is_empty() {
        return Err(
            "usage: tminus-verify [--json path] [--timeout seconds] <program.json>...".into(),
        );
    }
    let mut requested_ids = HashSet::new();
    let mut results = Vec::new();
    let mut rows = Vec::new();
    for path in paths {
        let raw = fs::read(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let program = vcgen::parse_program(&raw).map_err(|e| format!("{}: {e}", path.display()))?;
        if program.specs.is_empty() {
            return Err(format!("{}: program contains no specs", path.display()).into());
        }
        for spec in &program.specs {
            if !requested_ids.insert(spec.id.clone()) {
                return Err(format!("{}: duplicate spec id {}", path.display(), spec.id).into());
            }
            let (result, lines) = verify_spec(&program, spec, timeout);
            rows.push(lines);
            results.push(result);
        }
    }
    if let Some(path) = json {
        fs::write(path, serde_json::to_vec_pretty(&results)?)?;
    }
    let spec_w = results
        .iter()
        .map(|r| r.id.len())
        .max()
        .unwrap_or(4)
        .max("spec".len());
    let verdict_w = results
        .iter()
        .map(|r| r.verdict.len())
        .max()
        .unwrap_or(7)
        .max("verdict".len());
    let expect_w = results
        .iter()
        .map(|r| r.expect.len())
        .max()
        .unwrap_or(6)
        .max("expect".len());

    println!(
        "{:<spec_w$}  {:<expect_w$}  {:<verdict_w$}  pass/fail",
        "spec", "expect", "verdict"
    );
    for (row, lines) in results.iter().zip(rows) {
        println!(
            "{:<spec_w$}  {:<expect_w$}  {:<verdict_w$}  {}",
            row.id,
            row.expect,
            row.verdict,
            if passes(row) { "pass" } else { "fail" }
        );
        if row.verdict == "vacuous" {
            println!("  premises unsatisfiable");
        }
        if row.conditional {
            println!("  {} under assumptions", row.verdict);
        }
        for a in &row.assumptions {
            println!(
                "  {} {} at {} {}",
                a.kind,
                a.target,
                a.location,
                a.predicate
                    .clone()
                    .or_else(|| a
                        .implementor_limit
                        .map(|limit| format!("(implementor limit {limit} exceeded)")))
                    .unwrap_or_default()
            );
        }
        for ob_line in lines {
            println!("  {ob_line}");
        }
        if row.verdict == "timeout" || row.verdict.starts_with("unknown(") {
            println!("  model unavailable ({})", row.verdict);
        }
    }

    Ok(results.iter().all(passes))
}

/// `expect: "error"` means the spec could not be built, never that the solver or
/// witness extraction failed on a query that was built.
fn passes(row: &SpecResult) -> bool {
    row.expect == row.verdict
        && (row.verdict != "error"
            || row
                .error
                .as_ref()
                .is_some_and(|e| matches!(e.stage.as_str(), "vc" | "encode")))
}

fn verify_spec(
    program: &Program,
    spec: &vcgen::ir::Spec,
    timeout: Duration,
) -> (SpecResult, Vec<String>) {
    let start = Instant::now();
    let expect = expect_label(spec.expect);
    let mut result = SpecResult {
        id: spec.id.clone(),
        assumptions: vec![],
        conditional: false,
        expect: expect.into(),
        verdict: "error".into(),
        elapsed_ms: 0,
        check_safety: spec.check_safety,
        obligations: vec![],
        error: None,
    };
    let mut lines = Vec::new();
    match generate(program, spec) {
        Err(e) => {
            result.error = Some(BuildError {
                stage: "vc".into(),
                message: e.to_string(),
            })
        }
        Ok(mut vc) => {
            for site in vc.call_assumptions.drain(..) {
                result.assumptions.push(ReportedAssumption {
                    kind: site.kind.into(),
                    implementor_limit: site.implementor_limit,
                    target: match site.target {
                        vcgen::CallTarget::Contract(id) => {
                            program.contract_targets[id.0 as usize].clone()
                        }
                        vcgen::CallTarget::Named(name) => name,
                    },
                    predicate: site.predicate,
                    location: site.origin.location(&program.files),
                });
            }
            result.conditional = !result.assumptions.is_empty();
            let cfg = EncoderConfig {
                use_bounds: false,
                check_safety: spec.check_safety,
            };
            let mut models = std::collections::BTreeMap::new();
            let mut included = Vec::new();
            match encode(&vc, cfg) {
                Err(e) => {
                    result.error = Some(BuildError {
                        stage: "encode".into(),
                        message: e.to_string(),
                    })
                }
                Ok(query) => {
                    let outcome = run(&query, spec.expect, timeout);
                    result.verdict = verdict_label(&outcome.verdict);
                    if let Verdict::Error(reason) = outcome.verdict {
                        result.error = Some(BuildError {
                            stage: "solver".into(),
                            message: reason,
                        });
                    } else if let Some(message) = outcome.witness_error {
                        result.verdict = "error".into();
                        result.error = Some(BuildError {
                            stage: "witness".into(),
                            message,
                        });
                    } else {
                        models = outcome.models;
                    }
                    included = outcome.obligations;
                    lines = format_obligations(&program.files, &vc.obligations, &included);
                }
            }
            for (i, ob) in vc.obligations.iter().enumerate() {
                let span = ob.origin.span;
                let report = ReportedObligation {
                    kind: obligation_kind_label(ob.kind).into(),
                    path: span
                        .and_then(|s| program.files.get(s.file.0 as usize))
                        .map(|f| f.path.clone()),
                    line: span.map(|s| s.line),
                    col: span.map(|s| s.col),
                    spec: ob
                        .origin
                        .spec
                        .as_ref()
                        .map(|s| format!("{}:{}", s.spec, s.field)),
                    model: models.remove(&ObligationId(i as u32)),
                    included: included.contains(&ObligationId(i as u32)),
                };
                if let Some(values) = &report.model {
                    let location = match (&report.path, report.line, report.col) {
                        (Some(path), Some(line), Some(col)) => format!("{path}:{line}:{col}"),
                        _ => ob.origin.location(&program.files),
                    };
                    lines.push(format!("failed {} at {location}", report.kind));
                    lines.extend(
                        values
                            .iter()
                            .map(|(name, value)| format!("  {name} = {value}")),
                    );
                }
                result.obligations.push(report);
            }
        }
    }
    if let Some(err) = &result.error {
        eprintln!("{}: {}: {}", spec.id, err.stage, err.message)
    }
    result.elapsed_ms = start.elapsed().as_millis();
    (result, lines)
}

fn format_obligations(
    files: &[File],
    all: &[Obligation],
    included: &[ObligationId],
) -> Vec<String> {
    let mut lines = Vec::new();
    for (idx, ob) in all.iter().enumerate() {
        if ob.kind == ObligationKind::Postcondition {
            continue;
        }
        let kind = obligation_kind_label(ob.kind);
        let loc = ob.origin.location(files);
        let excluded = if included.contains(&ObligationId(idx as u32)) {
            ""
        } else {
            " (excluded)"
        };
        lines.push(format!("{kind} {loc}{excluded}"));
    }
    lines
}

fn obligation_kind_label(kind: ObligationKind) -> &'static str {
    match kind {
        ObligationKind::Trap(trap) => trap.as_str(),
        ObligationKind::LoopExhaustion => "loop_exhaustion",
        ObligationKind::AppendBound => "append_bound",
        ObligationKind::CopyBound => "copy_bound",
        ObligationKind::Postcondition => "postcondition",
    }
}

fn expect_label(e: Expect) -> &'static str {
    match e {
        Expect::Sat => "sat",
        Expect::Unsat => "unsat",
        Expect::Error => "error",
        Expect::Vacuous => "vacuous",
    }
}

fn verdict_label(v: &Verdict) -> String {
    match v {
        Verdict::Sat => "sat".into(),
        Verdict::Unsat => "unsat".into(),
        Verdict::Vacuous => "vacuous".into(),
        Verdict::Timeout => "timeout".into(),
        Verdict::Unknown(r) => format!("unknown({r})"),
        Verdict::Error(_) => "error".into(),
    }
}
