use std::env;
use std::fs;
use std::process::ExitCode;
use std::time::Duration;

use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use vcgen::generate;
use vcgen::ir::{Expect, Program};

const DEFAULT_TIMEOUT: Duration = Duration::from_secs(60);

fn main() -> ExitCode {
    let mut args = env::args_os();
    let _bin = args.next();
    let Some(path) = args.next() else {
        eprintln!("usage: tminus-verify <program.json>");
        return ExitCode::FAILURE;
    };
    if args.next().is_some() {
        eprintln!("usage: tminus-verify <program.json>");
        return ExitCode::FAILURE;
    }

    let raw = match fs::read_to_string(&path) {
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

    let cfg = EncoderConfig { use_bounds: false };
    let mut rows = Vec::with_capacity(program.specs.len());
    let mut all_passed = true;

    for spec in &program.specs {
        let exp_str = expect_label(spec.expect);
        match generate(&program, spec)
            .and_then(|vc| encode(&vc, cfg).map_err(|e| vcgen::VcError::InvalidIr(e.to_string())))
        {
            Ok(query) => {
                let outcome = run(&query, spec.expect, DEFAULT_TIMEOUT);
                let passed = matches!(
                    (outcome.expected, &outcome.verdict),
                    (Expect::Sat, Verdict::Sat) | (Expect::Unsat, Verdict::Unsat)
                );
                if !passed {
                    all_passed = false;
                }
                rows.push((
                    spec.id.clone(),
                    exp_str.to_owned(),
                    verdict_label(&outcome.verdict),
                    if passed { "pass" } else { "fail" }.to_owned(),
                ));
            }
            Err(err) => {
                eprintln!("{}: {err}", spec.id);
                all_passed = false;
                rows.push((
                    spec.id.clone(),
                    exp_str.to_owned(),
                    "error".to_owned(),
                    "fail".to_owned(),
                ));
            }
        }
    }

    let spec_w = rows
        .iter()
        .map(|(s, _, _, _)| s.len())
        .max()
        .unwrap_or(4)
        .max("spec".len());
    let verdict_w = rows
        .iter()
        .map(|(_, _, v, _)| v.len())
        .max()
        .unwrap_or(7)
        .max("verdict".len());

    println!(
        "{:<spec_w$}  {:<6}  {:<verdict_w$}  pass/fail",
        "spec", "expect", "verdict"
    );
    for (spec, expect, verdict, status) in &rows {
        println!("{spec:<spec_w$}  {expect:<6}  {verdict:<verdict_w$}  {status}");
    }

    if all_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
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
