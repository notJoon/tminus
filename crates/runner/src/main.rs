use std::collections::HashSet;
use std::env;
use std::fs;
use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use vcgen::ir::{Expect, File, Program, Span};
use vcgen::{Obligation, ObligationId, ObligationKind, Origin, generate};

const DEFAULT_TIMEOUT: Duration = Duration::from_secs(60);

struct SpecReport {
    spec: String,
    expect: &'static str,
    verdict: String,
    status: &'static str,
    obligations: Vec<String>,
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let (path, source_root) = match args.as_slice() {
        [path] if path != "--source-root" => (path, Path::new(".")),
        [flag, root, path] if flag == "--source-root" => (path, Path::new(root)),
        _ => {
            eprintln!("usage: tminus-verify [--source-root <dir>] <program.json>");
            return ExitCode::FAILURE;
        }
    };

    let raw = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("read {}: {err}", path.to_string_lossy());
            return ExitCode::FAILURE;
        }
    };
    let program: Program = match serde_json::from_str(&raw) {
        Ok(p) => p,
        Err(err) => {
            eprintln!("parse {}: {err}", path.to_string_lossy());
            return ExitCode::FAILURE;
        }
    };

    if program.specs.is_empty() {
        eprintln!("{}: program contains no specs", path.to_string_lossy());
        return ExitCode::FAILURE;
    }

    let mut requested_ids = HashSet::with_capacity(program.specs.len());
    for spec in &program.specs {
        if !requested_ids.insert(spec.id.as_str()) {
            eprintln!("{}: duplicate spec id {}", path.to_string_lossy(), spec.id);
            return ExitCode::FAILURE;
        }
    }

    // TODO: record line and column in ir.Span at lowering, where token.FileSet already
    // has them, and drop --source-root and this source read.
    let sources: Vec<Option<Vec<u8>>> = program
        .files
        .iter()
        .map(|f| {
            let path = source_root.join(&f.path);
            match fs::read(&path) {
                Ok(bytes) => Some(bytes),
                Err(err) => {
                    eprintln!("warning: read {}: {err}", path.display());
                    None
                }
            }
        })
        .collect();

    let mut rows = Vec::with_capacity(program.specs.len());
    let mut all_passed = true;

    for spec in &program.specs {
        let exp_str = expect_label(spec.expect);
        let cfg = EncoderConfig {
            use_bounds: false,
            check_safety: spec.check_safety,
        };
        let built = generate(&program, spec)
            .map_err(|e| e.to_string())
            .and_then(|vc| Ok((encode(&vc, cfg).map_err(|e| e.to_string())?, vc)));
        match built {
            Ok((query, vc)) => {
                let outcome = run(&query, spec.expect, DEFAULT_TIMEOUT);
                let passed = matches!(
                    (outcome.expected, &outcome.verdict),
                    (Expect::Sat, Verdict::Sat) | (Expect::Unsat, Verdict::Unsat)
                );
                if !passed {
                    all_passed = false;
                }
                let obligations = format_obligations(
                    &program.files,
                    &sources,
                    &vc.obligations,
                    &outcome.obligations,
                );
                rows.push(SpecReport {
                    spec: spec.id.clone(),
                    expect: exp_str,
                    verdict: verdict_label(&outcome.verdict),
                    status: if passed { "pass" } else { "fail" },
                    obligations,
                });
            }
            Err(err) => {
                eprintln!("{}: {err}", spec.id);
                all_passed = false;
                rows.push(SpecReport {
                    spec: spec.id.clone(),
                    expect: exp_str,
                    verdict: "error".to_owned(),
                    status: "fail",
                    obligations: Vec::new(),
                });
            }
        }
    }

    let spec_w = rows
        .iter()
        .map(|r| r.spec.len())
        .max()
        .unwrap_or(4)
        .max("spec".len());
    let verdict_w = rows
        .iter()
        .map(|r| r.verdict.len())
        .max()
        .unwrap_or(7)
        .max("verdict".len());

    println!(
        "{:<spec_w$}  {:<6}  {:<verdict_w$}  pass/fail",
        "spec", "expect", "verdict"
    );
    for row in &rows {
        println!(
            "{:<spec_w$}  {:<6}  {:<verdict_w$}  {}",
            row.spec, row.expect, row.verdict, row.status
        );
        for ob_line in &row.obligations {
            println!("  {ob_line}");
        }
    }

    if all_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn format_obligations(
    files: &[File],
    sources: &[Option<Vec<u8>>],
    all: &[Obligation],
    included: &[ObligationId],
) -> Vec<String> {
    let mut lines = Vec::new();
    for (idx, ob) in all.iter().enumerate() {
        if ob.kind == ObligationKind::Postcondition {
            continue;
        }
        let kind = obligation_kind_label(ob.kind);
        let loc = format_origin_location(files, sources, &ob.origin);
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

fn format_origin_location(files: &[File], sources: &[Option<Vec<u8>>], origin: &Origin) -> String {
    if let Some(span) = origin.span {
        return format_span(files, sources, span);
    }
    if let Some(spec) = &origin.spec {
        return format!("{}:{}", spec.spec, spec.field);
    }
    format!("func#{}@stmt#{}", origin.func.0, origin.stmt.0)
}

fn format_span(files: &[File], sources: &[Option<Vec<u8>>], span: Span) -> String {
    let idx = span.file.0 as usize;
    let path = files
        .get(idx)
        .map(|f| f.path.as_str())
        .unwrap_or("<unknown>");
    if let Some(Some(bytes)) = sources.get(idx)
        && let Some((line, col)) = byte_offset_to_line_col(bytes, span.start as usize)
    {
        return format!("{path}:{line}:{col}");
    }
    format!("{path}:{}..{}", span.start, span.end)
}

fn byte_offset_to_line_col(bytes: &[u8], offset: usize) -> Option<(usize, usize)> {
    let before = bytes.get(..offset)?;
    let line = before.iter().filter(|&&b| b == b'\n').count() + 1;
    let line_start = before
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    Some((line, offset - line_start + 1))
}

fn expect_label(e: Expect) -> &'static str {
    match e {
        Expect::Sat => "sat",
        Expect::Unsat => "unsat",
    }
}

fn verdict_label(v: &Verdict) -> String {
    match v {
        Verdict::Sat => "sat".into(),
        Verdict::Unsat => "unsat".into(),
        Verdict::Timeout => "timeout".into(),
        Verdict::Unknown(r) => format!("unknown({r})"),
        Verdict::Error(e) => format!("error({e})"),
    }
}
