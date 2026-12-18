//! Run one spec, then project its typed obligations and solver outcome into the report.
use crate::playback::{Replay, run_playback};
use runner::report::{BuildError, ReportedAssumption, ReportedObligation, SpecResult};
use runner::{SolverOutcome, Verdict, run_safety_scan, run_with_model};
use smtenc::{EncoderConfig, encode};
use std::env;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};
use vcgen::ir::{Expect, Program, Spec};
use vcgen::{CallTarget, ObligationId, ObligationKind, VerificationConditions, generate};

type WorkerResult = (SpecResult, Option<Result<Replay, String>>);

pub enum ProgramInput<'a> {
    Direct(&'a Path),
    Lowered { id: String, raw: Vec<u8> },
}

impl ProgramInput<'_> {
    pub fn id(&self) -> String {
        match self {
            Self::Direct(path) => path.display().to_string(),
            Self::Lowered { id, .. } => id.clone(),
        }
    }

    /// Reads and indexes the program in a child so a blocked read or slow parse
    /// still honours the timeout. The child echoes the bytes it read.
    pub fn load(&self, hash: bool, timeout: Duration) -> io::Result<(Vec<u8>, Vec<SpecResult>)> {
        let mut cmd = Command::new(env::current_exe()?);
        cmd.arg("read-ir");
        if hash {
            cmd.arg("--hash");
        }
        let input = match self {
            Self::Lowered { raw, .. } => raw.as_slice(),
            Self::Direct(path) => {
                cmd.arg("--").arg(path);
                &[]
            }
        };
        let mut raw = crate::process::checked_output(&mut cmd, input, timeout)?;
        let split = raw
            .iter()
            .rposition(|&byte| byte == b'\n')
            .ok_or_else(|| io::Error::other("missing IR index"))?;
        let specs = serde_json::from_slice(&raw[split + 1..])?;
        raw.truncate(split);
        Ok((raw, specs))
    }
}

/// Builds the row every stage reports when `err` stopped it.
pub fn error_row(base: SpecResult, stage: &str, err: &io::Error) -> SpecResult {
    SpecResult {
        verdict: if err.kind() == io::ErrorKind::TimedOut {
            "timeout"
        } else {
            "error"
        }
        .into(),
        error: Some(BuildError {
            stage: stage.into(),
            message: err.to_string(),
        }),
        ..base
    }
}

fn spec_index(raw: &[u8], hash: bool) -> io::Result<Vec<SpecResult>> {
    let program = vcgen::parse_program(raw).map_err(io::Error::other)?;
    if program.specs.is_empty() {
        return Err(io::Error::other("program contains no specs"));
    }
    let mut specs: Vec<_> = program.specs.iter().map(base_result).collect();
    if hash {
        let ir = serde_json::from_slice(raw)?;
        for (index, spec) in specs.iter_mut().enumerate() {
            spec.ir_hash = Some(crate::drift::ir_hash(&ir, index).map_err(io::Error::other)?);
        }
    }
    Ok(specs)
}

pub fn read_ir(path: Option<&Path>, hash: bool) -> io::Result<()> {
    let raw = if let Some(path) = path {
        std::fs::read(path)
            .map_err(|e| io::Error::other(format!("read {}: {e}", path.display())))?
    } else {
        let mut raw = Vec::new();
        io::stdin().read_to_end(&mut raw)?;
        raw
    };
    let specs = spec_index(&raw, hash)?;
    let mut out = io::stdout().lock();
    out.write_all(&raw)?;
    out.write_all(b"\n")?;
    serde_json::to_writer(out, &specs)?;
    Ok(())
}

pub fn worker(
    index: usize,
    scan: bool,
    playback: bool,
    raw_model: bool,
    timeout: Duration,
) -> io::Result<()> {
    let start = Instant::now();
    let mut raw = Vec::new();
    io::stdin().read_to_end(&mut raw)?;
    let program = vcgen::parse_program(&raw).map_err(io::Error::other)?;
    let spec = program
        .specs
        .get(index)
        .ok_or_else(|| io::Error::other("invalid spec index"))?;
    let result = verify(
        &program,
        spec,
        timeout.saturating_sub(start.elapsed()),
        raw_model,
        scan,
        playback,
    );
    serde_json::to_writer(io::stdout().lock(), &result)?;
    Ok(())
}

pub enum VerificationMode<'a> {
    Check,
    Scan,
    Playback(&'a Path),
}

impl VerificationMode<'_> {
    pub fn verify(
        &self,
        raw: &[u8],
        index: usize,
        base: SpecResult,
        timeout: Duration,
        raw_model: bool,
    ) -> SpecResult {
        let start = Instant::now();
        let run = || -> io::Result<WorkerResult> {
            let mut cmd = Command::new(env::current_exe()?);
            cmd.arg("worker")
                .arg(index.to_string())
                .arg(timeout.as_millis().min(u64::MAX.into()).to_string());
            if matches!(self, Self::Scan) {
                cmd.arg("--scan");
            }
            if matches!(self, Self::Playback(_)) {
                cmd.arg("--playback");
            }
            if raw_model {
                cmd.arg("--raw-model");
            }
            let stdout =
                crate::process::checked_output(&mut cmd, raw, timeout).map_err(|e| {
                    match e.kind() {
                        io::ErrorKind::TimedOut => e,
                        _ => io::Error::other(format!("worker: {e}")),
                    }
                })?;
            Ok(serde_json::from_slice(&stdout)?)
        };
        match run() {
            Ok((mut row, plan)) => {
                row.ir_hash = base.ir_hash;
                if let (Self::Playback(dir), Some(plan)) = (self, plan) {
                    let result = run_playback(dir, plan, timeout.saturating_sub(start.elapsed()));
                    if result.status == "timeout" {
                        row.verdict = "timeout".into();
                    }
                    row.playback = Some(result);
                }
                row
            }
            Err(err) => SpecResult {
                elapsed_ms: start.elapsed().as_millis(),
                ..error_row(base, "verify", &err)
            },
        }
    }
}

fn base_result(spec: &Spec) -> SpecResult {
    SpecResult {
        id: spec.id.clone(),
        expect: expect_label(spec.expect).into(),
        check_safety: spec.check_safety,
        ..Default::default()
    }
}

fn verify(
    program: &Program,
    spec: &Spec,
    timeout: Duration,
    raw_model: bool,
    scan: bool,
    playback: bool,
) -> WorkerResult {
    let start = Instant::now();
    let base = base_result(spec);
    let vc = match generate(program, spec) {
        Ok(vc) => vc,
        Err(e) => {
            return (
                SpecResult {
                    verdict: "error".into(),
                    error: Some(BuildError {
                        stage: "vc".into(),
                        message: e.to_string(),
                    }),
                    elapsed_ms: start.elapsed().as_millis(),
                    ..base
                },
                None,
            );
        }
    };
    let (verdict, error, outcome) = match solve(
        scan,
        &vc,
        spec,
        timeout.saturating_sub(start.elapsed()),
        (!raw_model).then_some(program),
    ) {
        Ok(result) => {
            let (verdict, error) = reported_verdict(&result);
            (verdict, error, Some(result))
        }
        Err(e) => (
            "error".into(),
            Some(BuildError {
                stage: "encode".into(),
                message: e.to_string(),
            }),
            None,
        ),
    };
    let playback = match (playback, &outcome) {
        (true, Some(result))
            if result.verdict == Verdict::Sat && result.witness_error.is_none() =>
        {
            Some(plan_playback(program, spec, &vc, result))
        }
        _ => None,
    };
    let obligations = report_obligations(program, &vc, outcome);
    let assumptions: Vec<_> = vc
        .call_assumptions
        .into_iter()
        .map(|site| ReportedAssumption {
            kind: site.kind.into(),
            implementor_limit: site.implementor_limit,
            target: match site.target {
                CallTarget::Contract(id) => program.contract_targets[id.0 as usize].clone(),
                CallTarget::Named(name) => name,
            },
            predicate: site.predicate,
            location: site.origin.location(&program.files),
        })
        .collect();
    let elapsed_ms = start.elapsed().as_millis();
    (
        SpecResult {
            verdict,
            error,
            obligations,
            conditional: !assumptions.is_empty(),
            assumptions,
            elapsed_ms,
            ..base
        },
        playback,
    )
}

fn solve(
    scan: bool,
    vc: &VerificationConditions,
    spec: &Spec,
    timeout: Duration,
    names: Option<&Program>,
) -> Result<SolverOutcome, smtenc::EncodeError> {
    let start = Instant::now();
    let mut query = encode(
        vc,
        EncoderConfig {
            check_safety: spec.check_safety,
        },
    )?;
    let remaining = timeout.saturating_sub(start.elapsed());
    Ok(if scan {
        run_safety_scan(&mut query, spec.expect, remaining, names)
    } else {
        run_with_model(&query, spec.expect, remaining, names)
    })
}

fn plan_playback(
    program: &Program,
    spec: &Spec,
    vc: &VerificationConditions,
    result: &SolverOutcome,
) -> Result<Replay, String> {
    if !vc.call_assumptions.is_empty() {
        return Err("harness depends on abstract/external assumptions".into());
    }
    let (id, model) = result
        .models
        .first_key_value()
        .ok_or("no counterexample model available")?;
    let ob = vc
        .obligations
        .get(id.0 as usize)
        .ok_or("missing witness obligation")?;
    Replay::prepare(program, spec, ob, model)
}

fn reported_verdict(result: &SolverOutcome) -> (String, Option<BuildError>) {
    let verdict = verdict_label(&result.verdict);
    let error = |stage: &str, message: &str| {
        Some(BuildError {
            stage: stage.into(),
            message: message.into(),
        })
    };
    match (&result.verdict, &result.solver_note, &result.witness_error) {
        (Verdict::Error(message), ..) | (_, Some(message), _) => {
            (verdict, error("solver", message))
        }
        (_, _, Some(message)) => ("error".into(), error("witness", message)),
        _ => (verdict, None),
    }
}

fn report_obligations(
    program: &Program,
    vc: &VerificationConditions,
    outcome: Option<SolverOutcome>,
) -> Vec<ReportedObligation> {
    let (mut models, included) = outcome
        .map(|result| (result.models, result.obligations))
        .unwrap_or_default();
    vc.obligations
        .iter()
        .enumerate()
        .map(|(i, ob)| {
            let id = ObligationId(i as u32);
            let span = ob.origin.span;
            let model = models.remove(&id);
            let predicate = match (&ob.kind, &vc.terms[ob.predicate.0 as usize].op) {
                (ObligationKind::Postcondition, vcgen::term::TermOp::Raw(id))
                    if model.is_some() =>
                {
                    Some(vc.raws[id.0 as usize].text.clone())
                }
                _ => None,
            };
            ReportedObligation {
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
                model,
                predicate,
                included: included.contains(&id),
            }
        })
        .collect()
}

fn obligation_kind_label(kind: ObligationKind) -> &'static str {
    match kind {
        ObligationKind::Trap(trap) => trap.as_str(),
        ObligationKind::LoopExhaustion => "loop_exhaustion",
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lowered_parse_timeouts_keep_distinct_baseline_ids() {
        let rows = ["First", "Second"].map(|id| {
            let input = ProgramInput::Lowered {
                id: id.into(),
                raw: b"invalid".to_vec(),
            };
            let err = input.load(false, Duration::ZERO).err().unwrap();
            let base = SpecResult {
                id: input.id(),
                ..Default::default()
            };
            let row = error_row(base, "input", &err);
            assert_eq!(row.verdict, "timeout");
            row
        });
        let path = env::temp_dir().join(format!("tminus-parse-{}.json", std::process::id()));
        std::fs::write(&path, serde_json::to_vec(&rows).unwrap()).unwrap();
        let baseline = runner::report::indexed(&path, |row: &SpecResult| &row.id);
        std::fs::remove_file(path).unwrap();
        let baseline = baseline.unwrap();
        assert!(baseline.contains_key("First") && baseline.contains_key("Second"));
    }
}
