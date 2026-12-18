//! Per-spec verification pipeline: index IR in an isolated subprocess, run VC
//! generation and SMT solving under a wall-clock budget, and project results.
use crate::output::error_row;
use crate::playback::{Replay, run_playback};
use runner::report::{BuildError, ReportedAssumption, ReportedObligation, SpecResult};
use smtenc::{EncoderConfig, encode};
use smtsolve::{SolverOutcome, Verdict, run_safety_scan, run_with_model};
use std::env;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};
use tminus_ir::ir::{Expect, Program, Spec};
use tminus_ir::term::TermOp;
use tminus_ir::{
    CallAssumption, CallTarget, CheckedProgram, ObligationId, ObligationKind,
    VerificationConditions,
};
use vcgen::generate;

type WorkerResult = (SpecResult, Option<Result<Replay, String>>);

/// Solver goal strategy for a worker invocation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum QueryKind {
    Check,
    Scan,
}

/// Immutable configuration passed to an isolated verification worker.
#[derive(Clone, Copy)]
pub struct WorkerOptions {
    pub query: QueryKind,
    pub plan_playback: bool,
    pub raw_model: bool,
}

/// Metadata available before a spec has been verified.
#[derive(serde::Deserialize, serde::Serialize)]
pub struct IndexedSpec {
    pub id: String,
    expect: String,
    check_safety: bool,
    ir_hash: Option<String>,
}

impl IndexedSpec {
    fn new(spec: &Spec, ir_hash: Option<String>) -> Self {
        Self {
            id: spec.id.clone(),
            expect: expect_label(spec.expect).into(),
            check_safety: spec.check_safety,
            ir_hash,
        }
    }

    fn into_row(self) -> SpecResult {
        SpecResult {
            id: self.id,
            expect: self.expect,
            check_safety: self.check_safety,
            ir_hash: self.ir_hash,
            ..Default::default()
        }
    }
}

/// Wire framing shared exclusively between `read_ir` and `ProgramInput::load`.
/// Appending a trailing JSON index newline-delimited after raw IR bytes avoids
/// base64/JSON-escaping multi-megabyte lowered programs over IPC.
mod indexed_ir {
    use super::*;

    pub fn write(mut out: impl Write, raw: &[u8], specs: &[IndexedSpec]) -> io::Result<()> {
        out.write_all(raw)?;
        out.write_all(b"\n")?;
        serde_json::to_writer(out, specs)?;
        Ok(())
    }

    pub fn read(mut framed: Vec<u8>) -> io::Result<(Vec<u8>, Vec<IndexedSpec>)> {
        let split = framed
            .iter()
            .rposition(|&byte| byte == b'\n')
            .ok_or_else(|| io::Error::other("missing IR index"))?;
        let specs = serde_json::from_slice(&framed[split + 1..])?;
        framed.truncate(split);
        Ok((framed, specs))
    }
}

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
    /// still honours the timeout.
    pub fn load(&self, hash: bool, timeout: Duration) -> io::Result<(Vec<u8>, Vec<IndexedSpec>)> {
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
        let framed = crate::process::checked_output(&mut cmd, input, timeout)?;
        indexed_ir::read(framed)
    }
}

fn spec_index(raw: &[u8], hash: bool) -> io::Result<Vec<IndexedSpec>> {
    let program = tminus_ir::parse_program(raw).map_err(io::Error::other)?;
    if program.specs.is_empty() {
        return Err(io::Error::other("program contains no specs"));
    }
    let ir_json = hash
        .then(|| serde_json::from_slice::<serde_json::Value>(raw))
        .transpose()?;
    program
        .specs
        .iter()
        .enumerate()
        .map(|(index, spec)| {
            let ir_hash = ir_json
                .as_ref()
                .map(|ir| crate::drift::ir_hash(ir, index).map_err(io::Error::other))
                .transpose()?;
            Ok(IndexedSpec::new(spec, ir_hash))
        })
        .collect()
}

pub fn read_ir(path: Option<&Path>, hash: bool) -> io::Result<()> {
    let raw = match path {
        Some(path) => std::fs::read(path)
            .map_err(|e| io::Error::other(format!("read {}: {e}", path.display())))?,
        None => {
            let mut buf = Vec::new();
            io::stdin().read_to_end(&mut buf)?;
            buf
        }
    };
    let specs = spec_index(&raw, hash)?;
    indexed_ir::write(io::stdout().lock(), &raw, &specs)
}

pub fn worker(index: usize, opts: WorkerOptions, timeout: Duration) -> io::Result<()> {
    let start = Instant::now();
    let mut raw = Vec::new();
    io::stdin().read_to_end(&mut raw)?;
    let program = tminus_ir::parse_program(&raw).map_err(io::Error::other)?;
    let spec = program
        .spec(index)
        .map_err(|_| io::Error::other("invalid spec index"))?;
    let result = verify(
        &program,
        spec,
        index,
        timeout.saturating_sub(start.elapsed()),
        opts,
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
    fn worker_options(&self, raw_model: bool) -> WorkerOptions {
        WorkerOptions {
            query: if matches!(self, Self::Scan) {
                QueryKind::Scan
            } else {
                QueryKind::Check
            },
            plan_playback: matches!(self, Self::Playback(_)),
            raw_model,
        }
    }

    pub fn verify(
        &self,
        raw: &[u8],
        index: usize,
        base: IndexedSpec,
        timeout: Duration,
        raw_model: bool,
    ) -> SpecResult {
        let start = Instant::now();
        let opts = self.worker_options(raw_model);
        let invoke_worker = || -> io::Result<WorkerResult> {
            let mut cmd = Command::new(env::current_exe()?);
            cmd.arg("worker")
                .arg(index.to_string())
                .arg(timeout.as_millis().min(u64::MAX.into()).to_string());
            if opts.query == QueryKind::Scan {
                cmd.arg("--scan");
            }
            if opts.plan_playback {
                cmd.arg("--plan-playback");
            }
            if opts.raw_model {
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

        match invoke_worker() {
            Ok((row, plan)) => {
                let row = SpecResult {
                    ir_hash: base.ir_hash,
                    ..row
                };
                match (self, plan) {
                    (Self::Playback(dir), Some(plan)) => {
                        let pb = run_playback(dir, plan, timeout.saturating_sub(start.elapsed()));
                        let verdict = if pb.status == "timeout" {
                            "timeout".into()
                        } else {
                            row.verdict
                        };
                        SpecResult {
                            verdict,
                            playback: Some(pb),
                            elapsed_ms: start.elapsed().as_millis(),
                            ..row
                        }
                    }
                    _ => row,
                }
            }
            Err(err) => SpecResult {
                elapsed_ms: start.elapsed().as_millis(),
                ..error_row(base.into_row(), "verify", &err)
            },
        }
    }
}

fn verify(
    program: &CheckedProgram,
    spec: &Spec,
    spec_index: usize,
    timeout: Duration,
    opts: WorkerOptions,
) -> WorkerResult {
    let start = Instant::now();
    let base = IndexedSpec::new(spec, None).into_row();
    let vc = match generate(program, spec_index) {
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
    let names = (!opts.raw_model).then_some(&**program);
    let (verdict, error, outcome) = match solve(
        opts.query,
        &vc,
        spec,
        timeout.saturating_sub(start.elapsed()),
        names,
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
    let playback = outcome
        .as_ref()
        .filter(|result| {
            opts.plan_playback && result.verdict == Verdict::Sat && result.witness_error.is_none()
        })
        .map(|result| plan_playback(program, spec, &vc, result));
    let input_order = vc
        .model_values
        .iter()
        .filter(|v| v.scope == tminus_ir::WitnessScope::Input)
        .map(|v| v.name.clone())
        .collect();
    let obligations = report_obligations(program, &vc, outcome);
    let assumptions = report_assumptions(program, vc.call_assumptions);
    (
        SpecResult {
            verdict,
            error,
            obligations,
            input_order,
            conditional: !assumptions.is_empty(),
            assumptions,
            elapsed_ms: start.elapsed().as_millis(),
            ..base
        },
        playback,
    )
}

fn report_assumptions(program: &Program, sites: Vec<CallAssumption>) -> Vec<ReportedAssumption> {
    sites
        .into_iter()
        .map(|site| ReportedAssumption {
            kind: site.kind.as_str().into(),
            implementor_limit: site.kind.implementor_limit(),
            target: match site.target {
                CallTarget::Contract(id) => program.contract_targets[id.index()].clone(),
                CallTarget::Named(name) => name,
            },
            predicate: site.predicate,
            location: site.origin.location(&program.files),
        })
        .collect()
}

fn solve(
    query_kind: QueryKind,
    vc: &VerificationConditions,
    spec: &Spec,
    timeout: Duration,
    names: Option<&Program>,
) -> Result<SolverOutcome, smtenc::EncodeError> {
    let start = Instant::now();
    let query = encode(
        vc,
        EncoderConfig {
            check_safety: spec.check_safety,
        },
    )?;
    let remaining = timeout.saturating_sub(start.elapsed());
    Ok(match query_kind {
        QueryKind::Scan => run_safety_scan(&query, spec.expect, remaining, names),
        QueryKind::Check => run_with_model(&query, spec.expect, remaining, names),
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
        .iter()
        .find(|(id, _)| {
            vc.obligations
                .get(id.0 as usize)
                .is_some_and(|ob| Replay::skip_reason(ob.kind).is_none())
        })
        .or_else(|| result.models.first_key_value())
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
            let predicate = match (&ob.kind, &vc.terms[ob.predicate].op) {
                (ObligationKind::Postcondition, TermOp::Raw(id)) if model.is_some() => {
                    vc.raw(*id).map(|raw| raw.text.clone())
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
        let mut report = crate::output::Report::default();
        for id in ["First", "Second"] {
            let input = ProgramInput::Lowered {
                id: id.into(),
                raw: b"invalid".to_vec(),
            };
            let err = input.load(false, Duration::ZERO).err().unwrap();
            report.push_unrun(input.id(), "input", &err, None);
        }
        let path = env::temp_dir().join(format!("tminus-parse-{}.json", std::process::id()));
        std::fs::write(&path, report.to_json()).unwrap();
        let baseline = runner::report::indexed(&path, |row: &SpecResult| &row.id);
        std::fs::remove_file(path).unwrap();
        let baseline = baseline.unwrap();
        assert_eq!(baseline["First"].verdict, "timeout");
        assert_eq!(baseline["Second"].verdict, "timeout");
    }
}
