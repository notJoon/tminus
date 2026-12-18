//! Run one spec, then project its typed obligations and solver outcome into the report.
use crate::playback::{Replay, run_playback};
use crate::process::Partial;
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

fn spec_index(raw: &[u8]) -> io::Result<Vec<SpecResult>> {
    let program = vcgen::parse_program(raw).map_err(io::Error::other)?;
    if program.specs.is_empty() {
        return Err(io::Error::other("program contains no specs"));
    }
    Ok(program.specs.iter().map(base_result).collect())
}

pub fn read_ir(path: Option<&Path>) -> io::Result<()> {
    let raw = if let Some(path) = path {
        std::fs::read(path)
            .map_err(|e| io::Error::other(format!("read {}: {e}", path.display())))?
    } else {
        let mut raw = Vec::new();
        io::stdin().read_to_end(&mut raw)?;
        raw
    };
    let specs = spec_index(&raw)?;
    // Send one snapshot plus a single-line index. The parent never reparses the input.
    let mut out = io::stdout().lock();
    out.write_all(&raw)?;
    out.write_all(b"\n")?;
    serde_json::to_writer(out, &specs)?;
    Ok(())
}

impl ProgramInput<'_> {
    pub fn failure(self, error: io::Error, elapsed: Duration) -> SpecResult {
        SpecResult {
            id: match self {
                Self::Direct(path) => path.display().to_string(),
                Self::Lowered { id, .. } => id,
            },
            verdict: if error.kind() == io::ErrorKind::TimedOut {
                "timeout"
            } else {
                "error"
            }
            .into(),
            elapsed_ms: elapsed.as_millis(),
            error: Some(BuildError {
                stage: "input".into(),
                message: error.to_string(),
            }),
            ..Default::default()
        }
    }

    pub fn load(&self, timeout: Duration) -> io::Result<(Vec<u8>, Vec<SpecResult>)> {
        let mut cmd = Command::new(env::current_exe()?);
        cmd.arg("read-ir");
        let input = match self {
            Self::Lowered { raw, .. } => raw.as_slice(),
            Self::Direct(path) => {
                cmd.arg("--").arg(path);
                &[]
            }
        };
        let output = crate::process::output(&mut cmd, input, timeout)?;
        if !output.status.success() {
            return Err(io::Error::other(
                String::from_utf8_lossy(&output.stderr).trim().to_owned(),
            ));
        }
        let mut raw = output.stdout;
        let split = raw
            .iter()
            .rposition(|&byte| byte == b'\n')
            .ok_or_else(|| io::Error::other("missing IR index"))?;
        let specs = serde_json::from_slice(&raw[split + 1..])?;
        raw.truncate(split);
        Ok((raw, specs))
    }
}

pub fn worker(
    index: usize,
    hash: bool,
    scan: bool,
    playback: bool,
    raw_model: bool,
    timeout: Duration,
) -> Result<(), Box<dyn std::error::Error>> {
    let start = Instant::now();
    let mut raw = Vec::new();
    io::stdin().read_to_end(&mut raw)?;
    let program = vcgen::parse_program(&raw)?;
    let spec = program.specs.get(index).ok_or("invalid spec index")?;
    let mut stdout = io::stdout().lock();
    if hash {
        let hash = crate::drift::ir_hash(&serde_json::from_slice(&raw)?, index)?;
        writeln!(stdout, "{hash}")?;
        stdout.flush()?;
    }
    let result = verify(
        &program,
        spec,
        timeout.saturating_sub(start.elapsed()),
        raw_model,
        scan,
        playback,
    );
    serde_json::to_writer(stdout, &result)?;
    Ok(())
}

fn hash_line(stdout: &[u8]) -> Option<(&str, &[u8])> {
    let split = stdout.iter().position(|&b| b == b'\n')?;
    Some((
        std::str::from_utf8(&stdout[..split]).ok()?,
        &stdout[split + 1..],
    ))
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
        hash: bool,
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
            if hash {
                cmd.arg("--hash");
            }
            if raw_model {
                cmd.arg("--raw-model");
            }
            let output = crate::process::output(&mut cmd, raw, timeout)?;
            if !output.status.success() {
                return Err(io::Error::other(format!(
                    "worker {}: {}",
                    output.status,
                    String::from_utf8_lossy(&output.stderr)
                )));
            }
            if hash {
                let (hash, json) = hash_line(&output.stdout)
                    .ok_or_else(|| io::Error::other("missing worker IR hash"))?;
                let (mut row, plan): WorkerResult = serde_json::from_slice(json)?;
                row.ir_hash = Some(hash.to_owned());
                return Ok((row, plan));
            }
            Ok(serde_json::from_slice(&output.stdout)?)
        };
        match run() {
            Ok((mut row, plan)) => {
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
                ir_hash: if hash {
                    err.get_ref()
                        .and_then(|e| e.downcast_ref::<Partial>())
                        .and_then(|p| hash_line(&p.stdout))
                        .map(|(hash, _)| hash.to_owned())
                } else {
                    None
                },
                verdict: if err.kind() == io::ErrorKind::TimedOut {
                    "timeout"
                } else {
                    "error"
                }
                .into(),
                error: Some(BuildError {
                    stage: "verify".into(),
                    message: err.to_string(),
                }),
                elapsed_ms: start.elapsed().as_millis(),
                ..base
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
    fn hash_survives_partial_utf8_in_body() {
        assert_eq!(hash_line(b"hash\n\xc3"), Some(("hash", &b"\xc3"[..])));
    }

    #[test]
    fn lowered_parse_timeouts_keep_distinct_baseline_ids() {
        let rows = ["First", "Second"].map(|id| {
            let input = ProgramInput::Lowered {
                id: id.into(),
                raw: b"invalid".to_vec(),
            };
            let err = input.load(Duration::ZERO).err().unwrap();
            let row = input.failure(err, Duration::ZERO);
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
