//! Run one spec, then project its typed obligations and solver outcome into the report.
use crate::playback::{Replay, run_playback};
use runner::report::{BuildError, ReportedAssumption, ReportedObligation, SpecResult};
use runner::{SolverOutcome, Verdict, run_safety_scan, run_with_model};
use smtenc::{EncoderConfig, encode};
use std::path::Path;
use std::time::{Duration, Instant};
use vcgen::ir::{Expect, Program, Spec};
use vcgen::{CallTarget, ObligationId, ObligationKind, VerificationConditions, generate};

pub enum VerificationMode<'a> {
    Check,
    Scan,
    Playback(&'a Path),
}

impl VerificationMode<'_> {
    pub fn verify(
        &self,
        program: &Program,
        spec: &Spec,
        timeout: Duration,
        raw_model: bool,
    ) -> SpecResult {
        let start = Instant::now();
        let base = SpecResult {
            id: spec.id.clone(),
            expect: expect_label(spec.expect).into(),
            check_safety: spec.check_safety,
            ..Default::default()
        };
        let vc = match generate(program, spec) {
            Ok(vc) => vc,
            Err(e) => {
                return SpecResult {
                    verdict: "error".into(),
                    error: Some(BuildError {
                        stage: "vc".into(),
                        message: e.to_string(),
                    }),
                    elapsed_ms: start.elapsed().as_millis(),
                    ..base
                };
            }
        };
        let (verdict, error, outcome) =
            match self.solve(&vc, spec, timeout, (!raw_model).then_some(program)) {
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
        let playback = match (self, &outcome) {
            (Self::Playback(dir), Some(result))
                if result.verdict == Verdict::Sat && result.witness_error.is_none() =>
            {
                Some((dir, plan_playback(program, spec, &vc, result)))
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
        SpecResult {
            verdict,
            error,
            obligations,
            conditional: !assumptions.is_empty(),
            assumptions,
            elapsed_ms,
            playback: playback.map(|(dir, plan)| run_playback(dir, plan)),
            ..base
        }
    }

    fn solve(
        &self,
        vc: &VerificationConditions,
        spec: &Spec,
        timeout: Duration,
        names: Option<&Program>,
    ) -> Result<SolverOutcome, smtenc::EncodeError> {
        let mut query = encode(
            vc,
            EncoderConfig {
                check_safety: spec.check_safety,
            },
        )?;
        Ok(match self {
            Self::Scan => run_safety_scan(&mut query, spec.expect, timeout, names),
            Self::Check | Self::Playback(_) => run_with_model(&query, spec.expect, timeout, names),
        })
    }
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
