//! Per-spec verification pipeline: index IR in an isolated subprocess, run VC
//! generation and SMT solving under a wall-clock budget, and project results.
use crate::output::error_row;
use crate::playback::{Replay, run_playback};
use runner::report::{BuildError, ReportedAssumption, ReportedObligation, SpecResult};
use smtenc::{EncoderConfig, encode};
use smtsolve::{SolverOutcome, Verdict, run_for_spec_with_progress};
use std::collections::{BTreeSet, HashMap};
use std::env;
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};
use tminus_ir::ir::{Expect, Program, Spec};
use tminus_ir::term::{TermId, TermOp};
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
    receiver_has_unexported_fields: bool,
    pub id: String,
    expect: String,
    check_safety: bool,
    ir_hash: Option<String>,
}

impl IndexedSpec {
    fn new(spec: &Spec, ir_hash: Option<String>) -> Self {
        Self {
            receiver_has_unexported_fields: spec.receiver_has_unexported_fields,
            id: spec.id.clone(),
            expect: expect_label(spec.expect).into(),
            check_safety: spec.check_safety,
            ir_hash,
        }
    }

    fn into_row(self) -> SpecResult {
        SpecResult {
            receiver_has_unexported_fields: self.receiver_has_unexported_fields,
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
    let progress = env::var_os("TMINUS_WORKER_PROGRESS").is_some();
    let stage = |name: &str| {
        if progress {
            println!("{} {name}", start.elapsed().as_millis());
        }
    };
    stage("ir");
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
        &stage,
    );
    serde_json::to_writer(io::stdout().lock(), &result)?;
    Ok(())
}

#[derive(Default)]
struct WorkerProgress {
    stage: String,
    started_ms: Option<u128>,
    generated_obligations: Option<usize>,
}

impl WorkerProgress {
    fn read(&mut self, bytes: &[u8]) {
        for line in bytes.split_inclusive(|&b| b == b'\n') {
            let Some((ms, marker)) = std::str::from_utf8(line)
                .ok()
                .and_then(|text| text.strip_suffix('\n'))
                .and_then(|text| text.split_once(' '))
            else {
                break;
            };
            let Ok(ms) = ms.parse() else { break };
            let stage = if let Some(count) = marker.strip_prefix("encode ") {
                let Ok(count) = count.parse() else { break };
                self.generated_obligations = Some(count);
                "encode"
            } else {
                marker
            };
            self.stage = stage.to_owned();
            self.started_ms = Some(ms);
        }
    }
}

pub enum VerificationMode<'a> {
    Check,
    /// Safety scan, replaying counterexamples natively in the package directory when present.
    Scan(Option<&'a Path>),
    Playback(&'a Path),
}

impl VerificationMode<'_> {
    fn worker_options(&self, raw_model: bool) -> WorkerOptions {
        WorkerOptions {
            query: if matches!(self, Self::Scan(_)) {
                QueryKind::Scan
            } else {
                QueryKind::Check
            },
            plan_playback: matches!(self, Self::Playback(_) | Self::Scan(Some(_))),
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
        let mut progress = WorkerProgress {
            stage: "verify".into(),
            ..Default::default()
        };
        let mut invoke_worker = || -> io::Result<WorkerResult> {
            let mut cmd = Command::new(env::current_exe()?);
            cmd.env("TMINUS_WORKER_PROGRESS", "1")
                .arg("worker")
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
            // Complete lines precede the single-line JSON result. A killed worker
            // may have written only part of that result or its last marker.
            let output = crate::process::output_with_timeout(&mut cmd, raw, timeout, |bytes| {
                progress.read(bytes);
            })?;
            let stdout = crate::process::check(output)
                .map_err(|e| io::Error::other(format!("worker: {e}")))?;
            Ok(serde_json::from_slice(
                stdout.rsplit(|&b| b == b'\n').next().unwrap_or_default(),
            )?)
        };

        match invoke_worker() {
            Ok((row, plan)) => {
                let mut row = SpecResult {
                    ir_hash: base.ir_hash,
                    ..row
                };
                if let (Self::Playback(dir) | Self::Scan(Some(dir)), Some(plan)) = (self, plan) {
                    let pb = run_playback(dir, plan, timeout.saturating_sub(start.elapsed()));
                    if matches!(self, Self::Playback(_)) && pb.status == "timeout" {
                        row.verdict = "timeout".into();
                    }
                    row.playback = Some(pb);
                    row.elapsed_ms = start.elapsed().as_millis();
                }
                row
            }
            Err(err) => SpecResult {
                elapsed_ms: start.elapsed().as_millis(),
                timeout_stage_started_ms: progress.started_ms,
                generated_obligation_count: progress.generated_obligations,
                ..error_row(base.into_row(), &progress.stage, &err)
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
    stage: &(impl Fn(&str) + Sync),
) -> WorkerResult {
    let start = Instant::now();
    let base = IndexedSpec::new(spec, None).into_row();
    stage("vc");
    let generate = if opts.plan_playback && opts.query == QueryKind::Scan {
        vcgen::generate_for_replay
    } else {
        generate
    };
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
        stage,
    ) {
        Ok(result) => {
            let (verdict, error) = reported_verdict(&result, program, &vc);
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
    stage("report");
    let playback = outcome
        .as_ref()
        .filter(|result| {
            opts.plan_playback && result.verdict == Verdict::Sat && result.witness_error.is_none()
        })
        .map(|result| match opts.query {
            QueryKind::Scan => plan_scan_playback(program, spec, &vc, result),
            QueryKind::Check => plan_playback(program, spec, &vc, result),
        });
    let input_order = vc
        .model_values
        .iter()
        .filter(|v| v.scope == tminus_ir::WitnessScope::Input)
        .map(|v| v.name.clone())
        .collect();
    let obligations = report_obligations(program, &vc, outcome);
    let reachability = private_input_assumptions(spec, &vc, &verdict, &obligations, opts);
    let mut assumptions = report_assumptions(program, vc.call_assumptions);
    assumptions.extend(reachability);
    (
        SpecResult {
            verdict,
            error,
            generated_obligation_count: Some(obligations.len()),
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

fn private_input_assumptions(
    spec: &Spec,
    vc: &VerificationConditions,
    verdict: &str,
    obligations: &[ReportedObligation],
    opts: WorkerOptions,
) -> Vec<ReportedAssumption> {
    if vc.private_inputs.term_ranges.is_empty() || !matches!(verdict, "sat" | "unsat") {
        return Vec::new();
    }
    let included = obligations.iter().enumerate().filter(|(_, ob)| ob.included);
    // A sat verdict depends on the counterexample the report shows, unsat on every included check.
    let selected: Vec<usize> = if verdict == "sat" {
        let mut failures = included
            .filter(|(_, ob)| ob.model.is_some())
            .map(|(i, _)| i);
        let failure = if opts.query == QueryKind::Scan {
            failures.min_by_key(|&i| crate::output::scan_priority(&obligations[i]))
        } else if opts.plan_playback {
            playback_obligation(vc, failures.map(|i| ObligationId(i as u32)))
                .map(ObligationId::index)
        } else {
            failures.next()
        };
        failure.into_iter().collect()
    } else {
        included.map(|(i, _)| i).collect()
    };
    let roots = vc.private_inputs.premises.iter().copied().chain(
        selected
            .iter()
            .flat_map(|&i| [vc.obligations[i].guard, vc.obligations[i].predicate]),
    );
    let choices = referenced_choices(vc, roots.collect());
    vc.private_inputs
        .term_ranges
        .iter()
        .filter(|(_, range)| choices.range((*range).clone()).next().is_some())
        .map(|(path, _)| ReportedAssumption {
            kind: "public_api_reachability".into(),
            target: path.clone(),
            location: spec.private_inputs[path].clone(),
            predicate: Some("the symbolic field value is reachable through the public API".into()),
            implementor_limit: None,
        })
        .collect()
}

/// Choice variables reachable from `pending`, following the same edges as witness collection.
fn referenced_choices(vc: &VerificationConditions, mut pending: Vec<TermId>) -> BTreeSet<usize> {
    let mut contracts = HashMap::<TermId, Vec<TermId>>::new();
    for witness in vc.applied_contracts.values().flatten() {
        contracts
            .entry(witness.result)
            .or_default()
            .push(witness.predicate);
    }
    let mut choices = BTreeSet::new();
    let mut visited = vec![false; vc.terms.len()];
    while let Some(id) = pending.pop() {
        if std::mem::replace(&mut visited[id.index()], true) {
            continue;
        }
        if let Some(predicates) = contracts.get(&id) {
            pending.extend(predicates);
        }
        let node = &vc.terms[id];
        match node.op {
            TermOp::Var(_) => {
                choices.insert(id.index());
            }
            TermOp::Raw(raw) => {
                pending.extend(
                    vc.raws[raw.index()]
                        .binds
                        .iter()
                        .zip(&node.args)
                        .filter_map(|(bind, arg)| bind.referenced.then_some(*arg)),
                );
            }
            _ => pending.extend(&node.args),
        }
    }
    choices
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
    stage: &(impl Fn(&str) + Sync),
) -> Result<SolverOutcome, smtenc::EncodeError> {
    let start = Instant::now();
    stage(&format!("encode {}", vc.obligations.len()));
    let query = encode(
        vc,
        EncoderConfig {
            check_safety: spec.check_safety,
        },
    )?;
    let remaining = timeout.saturating_sub(start.elapsed());
    stage("solver");
    Ok(run_for_spec_with_progress(
        &query,
        spec.expect,
        remaining,
        names,
        Some(vc),
        query_kind == QueryKind::Scan,
        stage,
    ))
}

/// The first candidate whose obligation can be replayed, or the first candidate.
fn playback_obligation(
    vc: &VerificationConditions,
    candidates: impl Iterator<Item = ObligationId>,
) -> Option<ObligationId> {
    candidates.min_by_key(|id| Replay::skip_reason(vc.obligations[id.index()].kind).is_some())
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
    let id = playback_obligation(vc, result.models.keys().copied())
        .ok_or("no counterexample model available")?;
    Replay::prepare(
        program,
        spec,
        &vc.obligations[id.index()],
        &result.models[&id],
    )
}

/// Renders the first failing obligation, in obligation order, whose model can be rebuilt in Go.
fn plan_scan_playback(
    program: &Program,
    spec: &Spec,
    vc: &VerificationConditions,
    result: &SolverOutcome,
) -> Result<Replay, String> {
    let replay = spec.replay.as_ref().ok_or("scan has no replay metadata")?;
    let row_reason = replay.skip.as_deref().or_else(|| {
        (!vc.call_assumptions.is_empty())
            .then_some("harness depends on abstract/external assumptions")
    });
    let first = result.models.keys().next().ok_or("no failing obligation")?;
    let site = |id: &ObligationId| {
        let ob = vc
            .obligations
            .get(id.index())
            .ok_or("missing witness obligation")?;
        Ok::<_, String>((
            ob,
            format!(
                "{} at {}",
                obligation_kind_label(ob.kind),
                ob.origin.location(&program.files)
            ),
        ))
    };
    if let Some(reason) = row_reason {
        return Err(format!("{}: {reason}", site(first)?.1));
    }
    let capture = vc.replay.as_ref().ok_or("scan has no replay capture")?;
    // A model renders at most once, since only the reported site depends on the obligation.
    let mut failed = vec![false; result.replay.len()];
    let mut reasons = Vec::new();
    for id in result.models.keys() {
        let (ob, site) = site(id)?;
        if let Some(reason) = Replay::skip_reason(ob.kind) {
            reasons.push(format!("{site}: {reason}"));
            continue;
        }
        let Some(model) = result.replay.iter().position(|(ids, _)| ids.contains(id)) else {
            reasons.push(format!("{site}: no replay model"));
            continue;
        };
        if std::mem::replace(&mut failed[model], true) {
            continue;
        }
        let attempt = result.replay[model]
            .1
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|values| {
                let inputs = capture.inputs.as_ref().map_err(Clone::clone)?;
                let args: Vec<_> = inputs
                    .iter()
                    .zip(values)
                    .map(|(input, value)| (input.name.as_str(), input.ty, value))
                    .collect();
                crate::scan_playback::render(program, replay, &args, &capture.objects)
            });
        match attempt {
            Ok(test) => return Ok(Replay::scan(program, ob, site, test)),
            Err(reason) => reasons.push(format!("{site}: {reason}")),
        }
    }
    Err(reasons.join("; "))
}

fn reported_verdict(
    result: &SolverOutcome,
    program: &Program,
    vc: &VerificationConditions,
) -> (String, Option<BuildError>) {
    let verdict = verdict_label(&result.verdict);
    let error = |stage: &str, message: &str| {
        Some(BuildError {
            stage: stage.into(),
            message: message.into(),
        })
    };
    match (&result.verdict, &result.solver_note, &result.witness_error) {
        (Verdict::Unsupported(site), _, extraction_error) => {
            let describe = |id: ObligationId, suffix: &str| {
                let ob = &vc.obligations[id.index()];
                let mut message = ob.origin.location(&program.files);
                message.push_str(suffix);
                if let Some(reason) = &ob.reason {
                    message.push_str(": ");
                    message.push_str(reason);
                }
                message
            };
            let message = match site {
                Some(id) => describe(*id, ": unsupported construct reached"),
                None => {
                    let sites = result
                        .obligations
                        .iter()
                        .filter(|id| vc.obligations[id.index()].kind.is_unsupported())
                        .map(|&id| describe(id, ""))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let err = extraction_error
                        .as_deref()
                        .unwrap_or("no failing site in model");
                    format!(
                        "unsupported construct reachable at one of: {sites} (witness extraction failed: {err})"
                    )
                }
            };
            (verdict, error("unsupported", &message))
        }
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
        Verdict::Error(_) | Verdict::Unsupported(_) => "error".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timeout_preserves_completed_vc_count_across_later_markers() {
        for (bytes, count, stage) in [
            (
                &b"0 vc\n3 encode 12\n8 solver.check\n9 report"[..],
                Some(12),
                "solver.check",
            ),
            (&b"0 vc\n3 encode 0\n"[..], Some(0), "encode"),
            (&b"0 vc\n3 encode 1"[..], None, "vc"),
        ] {
            let mut progress = WorkerProgress::default();
            progress.read(bytes);
            assert_eq!(progress.generated_obligations, count);
            assert_eq!(progress.stage, stage);
        }
    }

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

    fn quotient_wire() -> serde_json::Value {
        serde_json::from_str(include_str!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap()
    }

    fn unsupported_site() -> serde_json::Value {
        serde_json::json!({"kind":"trap","stmt":9,"trap":"unsupported","reason":"external call",
            "span":{"file":0,"start":171,"end":177,"line":6,"col":9},
            "cond":{"kind":"const","type":1,"bool":true}})
    }

    #[test]
    fn unsupported_reachability_precedes_other_verdicts() {
        use serde_json::json;
        for (premise, claim, budget, expected) in [
            ("(<= pre_d 3)", "false", 5, "error"),
            ("(= pre_d 3)", "(= post_r 4)", 5, "unsat"),
            ("(= pre_d 3)", "(= post_r 5)", 5, "sat"),
            ("false", "false", 5, "vacuous"),
            ("true", "false", 0, "timeout"),
        ] {
            let mut wire = quotient_wire();
            // The first site (d == 8) is infeasible. The model must identify the second (d == 0).
            wire["funcs"][1]["values"]
                .as_array_mut()
                .unwrap()
                .push(json!(1));
            let body = wire["funcs"][1]["body"].as_array_mut().unwrap();
            let mut earlier = unsupported_site();
            earlier["reason"] = json!("earlier site");
            earlier["stmt"] = json!(10);
            let mut eight = body[1].clone();
            eight["dst"] = json!(3);
            eight["stmt"] = json!(11);
            eight["args"][1]["int"] = json!("8");
            body[2] = json!({"kind":"if","stmt":2,"cond":{"kind":"value","id":1},"then":[unsupported_site()],"else":[]});
            body.splice(2..2, [eight, json!({"kind":"if","stmt":12,"cond":{"kind":"value","id":3},"then":[earlier],"else":[]})]);
            let harness = wire["funcs"][2]["body"].as_array_mut().unwrap();
            harness[2]["text"] = json!(premise);
            harness[6]["text"] = json!(claim);
            harness.insert(0,json!({"kind":"call","stmt":8,"args":[],"dsts":[],"callee":{"kind":"extern","name":"abstract","func":0,"iface":0}}));
            wire["specs"][0]["check_safety"] = json!(false);
            wire["specs"][0]["expect"] = json!("error");
            let p = tminus_ir::parse_program(&serde_json::to_vec(&wire).unwrap()).unwrap();
            for query in [QueryKind::Check, QueryKind::Scan] {
                let (row, playback) = verify(
                    &p,
                    &p.specs[0],
                    0,
                    Duration::from_secs(budget),
                    WorkerOptions {
                        query,
                        plan_playback: true,
                        raw_model: false,
                    },
                    &|_| {},
                );
                assert_eq!(
                    row.verdict,
                    expected,
                    "{premise}, {claim}: {:?}",
                    row.error.as_ref().map(|e| &e.message)
                );
                if expected == "error" {
                    let err = row.error.as_ref().unwrap();
                    assert_eq!(err.stage, "unsupported");
                    assert_eq!(
                        err.message,
                        "testdata/quotient/quotient.go:6:9: unsupported construct reached: external call"
                    );
                    let ob = row.obligations.iter().find(|o| o.model.is_some()).unwrap();
                    assert_eq!(
                        (
                            ob.kind.as_str(),
                            ob.path.as_deref(),
                            ob.line,
                            ob.col,
                            ob.included
                        ),
                        (
                            "unsupported",
                            Some("testdata/quotient/quotient.go"),
                            Some(6),
                            Some(9),
                            true
                        )
                    );
                    assert!(
                        row.conditional && row.assumptions.iter().any(|a| a.target == "abstract")
                    );
                    assert!(playback.is_none());
                    let mut report = crate::output::Report::default();
                    report.push_verified(row, &Default::default());
                    assert!(!report.all_passed());
                }
            }
        }
    }

    #[test]
    fn row_wide_skip_names_first_failing_site() {
        use serde_json::json;
        for skip in [Some("generic entry point"), None] {
            let mut wire = quotient_wire();
            wire["specs"][0]["replay"] = json!({"package":"p","func":"F","skip":skip});
            let harness = wire["funcs"][2]["body"].as_array_mut().unwrap();
            harness[6]["text"] = json!("false");
            harness.insert(0,json!({"kind":"call","stmt":8,"args":[],"dsts":[],"callee":{"kind":"extern","name":"abstract","func":0,"iface":0}}));
            let p = tminus_ir::parse_program(&serde_json::to_vec(&wire).unwrap()).unwrap();
            let (_, plan) = verify(
                &p,
                &p.specs[0],
                0,
                Duration::from_secs(5),
                WorkerOptions {
                    query: QueryKind::Scan,
                    plan_playback: true,
                    raw_model: false,
                },
                &|_| {},
            );
            let reason = plan.unwrap().err().unwrap();
            assert!(
                reason.contains(" at ")
                    && reason.ends_with(
                        skip.unwrap_or("harness depends on abstract/external assumptions")
                    ),
                "{reason}"
            );
        }
    }

    #[test]
    fn unsupported_diagnostics_without_site_or_reason() {
        use serde_json::json;
        let mut wire = quotient_wire();
        let mut other = unsupported_site();
        other["stmt"] = json!(10);
        other["span"]["line"] = json!(8);
        other["reason"] = json!("second call");
        wire["funcs"][1]["body"][2] = json!({"kind":"if","stmt":2,"cond":{"kind":"value","id":1},"then":[unsupported_site()],"else":[other]});
        let p = tminus_ir::parse_program(&serde_json::to_vec(&wire).unwrap()).unwrap();
        let mut vc = generate(&p, 0).unwrap();
        vc.obligations[0].reason = None;
        let mut q = encode(&vc, EncoderConfig::default()).unwrap();
        let run = |q: &smtenc::SmtQuery| smtsolve::run(q, Expect::Error, Duration::from_secs(5));
        let result = run(&q);
        let id = *result.models.keys().next().unwrap();
        vc.obligations[id.index()].reason = None;
        let loc = vc.obligations[id.index()].origin.location(&p.files);
        let message = reported_verdict(&result, &p, &vc).1.unwrap().message;
        assert_eq!(message, format!("{loc}: unsupported construct reached"));

        vc.obligations[1].reason = Some("second call".into());
        let missing = smtenc::ProbeId(q.probes.len());
        for w in &mut q.witnesses {
            w.values.push(smtenc::WitnessValue {
                name: "missing".into(),
                probe: missing,
                source: smtenc::WitnessSource::Binding(None),
            });
        }
        let result = run(&q);
        let err = reported_verdict(&result, &p, &vc).1.unwrap();
        assert_eq!(err.stage, "unsupported");
        assert_eq!(
            err.message,
            format!(
                "unsupported construct reachable at one of: testdata/quotient/quotient.go:6:9, testdata/quotient/quotient.go:8:9: second call (witness extraction failed: {})",
                result.witness_error.unwrap()
            )
        );
    }

    #[test]
    fn unsupported_in_defer_stops_remaining_defers_and_caller() {
        use serde_json::json;
        let mut wire = quotient_wire();
        let site = unsupported_site();
        let mut panic = site.clone();
        panic["trap"] = json!("no_panic");
        panic.as_object_mut().unwrap().remove("reason");
        wire["funcs"][1]["body"] = json!([panic, {"kind":"unwind","stmt":10,"body":[site]},
            {"kind":"unwind","stmt":11,"body":[unsupported_site()]}]);
        wire["specs"][0]["allow_panic"] = json!(true);
        let p = tminus_ir::parse_program(&serde_json::to_vec(&wire).unwrap()).unwrap();
        let vc = generate(&p, 0).unwrap();
        assert_eq!(vc.obligations.len(), 1);
        assert_eq!(vc.obligations[0].reason.as_deref(), Some("external call"));
    }
}
