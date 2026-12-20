//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

mod backend;
mod model;
mod script;

use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use smtenc::{EncoderConfig, SmtQuery, Witness, violation_goal};
use tminus_ir::ir::{Expect, Program};
use tminus_ir::{AssumptionId, ObligationId, ReplayValue, VerificationConditions};

pub use backend::{Z3_PARAMS, check_body};
pub use model::MAX_REPLAY_ELEMENTS;
pub use script::{CliScript, ScriptError, split_cli_script};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    /// A mandatory reachability check found a terminal unsupported operation.
    Unsupported(Option<ObligationId>),
    Unsat,
    /// The premises themselves are unsatisfiable.
    Vacuous,
    /// Keeps `get_reason_unknown()` verbatim.
    Unknown(String),
    /// Only an explicit solver timeout.
    Timeout,
    /// Load failure such as a wrong sort or an undeclared symbol.
    Error(String),
}

type Models = BTreeMap<ObligationId, BTreeMap<String, String>>;

/// Named concrete inputs from the model behind a counterexample, or why they are unavailable.
pub type ReplayModel = Result<Vec<(String, ReplayValue)>, String>;

#[derive(Default)]
struct Found {
    models: Models,
    /// Shared by the obligations that fail in the same model.
    replay: BTreeMap<ObligationId, Arc<ReplayModel>>,
}

/// Result of one query, collected in spec input order.
#[derive(Debug)]
pub struct SolverOutcome {
    pub spec: String,
    pub models: Models,
    /// Replay inputs for each counterexample in [`Self::models`] when the query requests replay.
    pub replay: BTreeMap<ObligationId, Arc<ReplayModel>>,
    pub verdict: Verdict,
    pub witness_error: Option<String>,
    pub solver_note: Option<String>,
    pub expected: Expect,
    pub obligations: Vec<ObligationId>,
    pub assumptions: Vec<AssumptionId>,
    pub config: EncoderConfig,
    pub raw_smt: bool,
    pub elapsed: Duration,
}

/// Runs one encoded `SmtQuery` and records elapsed time and metadata.
pub fn run(query: &SmtQuery, expected: Expect, timeout: Duration) -> SolverOutcome {
    run_with_model(query, expected, timeout, None)
}

pub fn run_with_model(
    query: &SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&Program>,
) -> SolverOutcome {
    run_for_spec(query, expected, timeout, program, None, false)
}

/// Runs a query with optional source predicates for diagnosing Z3 load errors.
pub fn run_for_spec(
    query: &SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&Program>,
    source: Option<&VerificationConditions>,
    scan: bool,
) -> SolverOutcome {
    run_for_spec_with_progress(query, expected, timeout, program, source, scan, &|_| {})
}

/// Reports transitions into solver preparation, satisfiability checking and model extraction.
pub fn run_for_spec_with_progress(
    query: &SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&Program>,
    source: Option<&VerificationConditions>,
    scan: bool,
    progress: &(impl Fn(&str) + Sync),
) -> SolverOutcome {
    let start = Instant::now();
    let remaining = || timeout.saturating_sub(start.elapsed());
    let (verdict, models) = check_goals(query, timeout, remaining, |goal, witnesses, budget| {
        solve_goal(
            query,
            goal,
            witnesses.into_iter(),
            budget,
            program,
            source,
            progress,
        )
    });
    let verdict = if verdict == Verdict::Unsat && !query.assumptions.is_empty() {
        match backend::solve(
            query.logic(),
            &query.body,
            remaining(),
            None,
            progress,
            |_| {},
        ) {
            Verdict::Sat => Verdict::Unsat,
            Verdict::Unsat => Verdict::Vacuous,
            other => other,
        }
    } else {
        verdict
    };
    let (found, witness_error) = match models {
        Ok(found) => (found, None),
        Err(err) => (Found::default(), Some(err)),
    };
    let outcome = SolverOutcome {
        models: found.models,
        replay: found.replay,
        witness_error,
        solver_note: None,
        spec: query.spec.clone(),
        verdict,
        expected,
        obligations: query.witnesses.iter().map(|w| w.obligation).collect(),
        assumptions: query.assumptions.clone(),
        config: query.config,
        raw_smt: !query.raws.is_empty(),
        elapsed: start.elapsed(),
    };
    if scan {
        scan_remaining(query, timeout, program, start, outcome, progress)
    } else {
        outcome
    }
}

fn check_goals<'a>(
    query: &'a SmtQuery,
    timeout: Duration,
    remaining: impl Fn() -> Duration,
    mut solve: impl FnMut(&str, Vec<&'a Witness>, Duration) -> (Verdict, Result<Found, String>),
) -> (Verdict, Result<Found, String>) {
    if !query.witnesses.iter().any(|w| w.unsupported) {
        return solve(&query.goal, query.witnesses.iter().collect(), timeout);
    }
    let (sites, ordinary): (Vec<_>, Vec<_>) = query.witnesses.iter().partition(|w| w.unsupported);
    let reachability = violation_goal(sites.iter().copied(), &query.probes);
    let (priority, models) = solve(&reachability, sites, remaining() / 2);
    match priority {
        Verdict::Sat => {
            let site = models
                .as_ref()
                .ok()
                .and_then(|m| m.models.keys().next().copied());
            return (Verdict::Unsupported(site), models);
        }
        Verdict::Unsat | Verdict::Unknown(_) | Verdict::Timeout => {}
        _ => return (priority, models),
    }

    let goal = violation_goal(ordinary.iter().copied(), &query.probes);
    let (verdict, models) = solve(&goal, ordinary, remaining());
    if verdict == Verdict::Unsat {
        (priority, models)
    } else {
        (verdict, models)
    }
}

fn solve_goal<'a>(
    query: &SmtQuery,
    goal: &str,
    witnesses: impl Iterator<Item = &'a Witness> + Send + Sync,
    timeout: Duration,
    program: Option<&Program>,
    source: Option<&VerificationConditions>,
    progress: &(impl Fn(&str) + Sync),
) -> (Verdict, Result<Found, String>) {
    let start = Instant::now();
    let full = format!("{}\n{goal}", query.body);
    let mut models = Ok(Found::default());
    let verdict = backend::solve(
        query.logic(),
        &full,
        timeout,
        source.map(|vc| (vc, query.config)),
        progress,
        |solver| {
            progress("solver.witness");
            models = solver
                .get_model()
                .ok_or_else(|| format!("spec {}: Z3 returned sat without a model", query.spec))
                .and_then(|model| {
                    model::extract_witnesses(
                        query,
                        witnesses,
                        &model,
                        program,
                        timeout.saturating_sub(start.elapsed()),
                    )
                });
        },
    );
    progress("solver");
    (verdict, models)
}

/// Searches for counterexamples across obligations within one time budget.
/// Follow-ups use the original premises and select witnesses without a counterexample.
/// The outcome retains models found before a follow-up timeout or solver failure.
pub fn run_safety_scan(
    query: &SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&Program>,
) -> SolverOutcome {
    run_for_spec(query, expected, timeout, program, None, true)
}

fn scan_remaining(
    query: &SmtQuery,
    timeout: Duration,
    program: Option<&Program>,
    start: Instant,
    mut result: SolverOutcome,
    progress: &(impl Fn(&str) + Sync),
) -> SolverOutcome {
    if result.verdict != Verdict::Sat || result.witness_error.is_some() {
        result.elapsed = start.elapsed();
        return result;
    }
    // A counterexample proved the premises satisfiable, so follow-ups skip the vacuity recheck.
    let unchecked = loop {
        let pending: Vec<&Witness> = query
            .witnesses
            .iter()
            .filter(|w| !w.unsupported && !result.models.contains_key(&w.obligation))
            .collect();
        let count = pending.len();
        if count == 0 {
            break None;
        }
        let remaining = timeout.saturating_sub(start.elapsed());
        let goal = violation_goal(pending.iter().copied(), &query.probes);
        let (verdict, models) = solve_goal(
            query,
            &goal,
            pending.iter().copied(),
            remaining,
            program,
            None,
            progress,
        );
        break match verdict {
            Verdict::Unsat => None,
            Verdict::Sat => match models {
                Ok(found) => {
                    result.models.extend(found.models);
                    result.replay.extend(found.replay);
                    continue;
                }
                Err(reason) => Some((count, reason)),
            },
            Verdict::Timeout => Some((count, "timeout".to_owned())),
            Verdict::Unknown(reason) => Some((count, format!("unknown ({reason})"))),
            Verdict::Error(reason) => Some((count, reason)),
            Verdict::Vacuous | Verdict::Unsupported(_) => {
                unreachable!("follow-up only solves the remaining goal")
            }
        };
    };
    if let Some((remaining, reason)) = unchecked {
        result.solver_note = Some(format!("{remaining} obligations unchecked after {reason}"));
    }
    result.elapsed = start.elapsed();
    result
}

#[cfg(test)]
mod tests {
    use tminus_ir::RawId;

    use super::*;

    const TEST_TIMEOUT: Duration = Duration::from_secs(5);

    fn site_query() -> SmtQuery {
        SmtQuery {
            spec: "reachability".into(),
            logic: "ALL".into(),
            body: "(declare-const site Bool)(assert (not site))(declare-const ordinary Bool)"
                .into(),
            goal: "(assert (not (and site ordinary)))".into(),
            assumptions: vec![],
            probes: vec!["site".into(), "ordinary".into()],
            string_literals: vec![],
            raws: vec![],
            replay: vec![],
            witnesses: (0..2)
                .map(|i| Witness {
                    unsupported: i == 0,
                    obligation: ObligationId(i),
                    holds: smtenc::ProbeId(i as usize),
                    values: vec![],
                })
                .collect(),
            config: EncoderConfig::default(),
        }
    }

    #[test]
    fn exhausted_replay_budget_preserves_witness() {
        let mut q = site_query();
        q.replay.push(tminus_ir::ReplayInput {
            name: "x".into(),
            value: Ok(tminus_ir::ReplayShape::Scalar(
                tminus_ir::ReplayScalar::Bool,
                smtenc::ProbeId(0),
            )),
        });
        let solver = z3::Solver::new();
        solver.assert(z3::ast::Bool::new_const("site").not());
        assert_eq!(solver.check(), z3::SatResult::Sat);
        let model = solver.get_model().unwrap();
        let found =
            model::extract_witnesses(&q, q.witnesses.iter().take(1), &model, None, Duration::ZERO)
                .unwrap();
        assert!(found.models.contains_key(&ObligationId(0)));
        assert_eq!(
            found.replay[&ObligationId(0)]
                .as_ref()
                .as_ref()
                .unwrap_err(),
            "replay extraction stopped to stay within the verification budget"
        );
    }

    #[test]
    fn literal_bytes_count_against_replay_budget() {
        let mut q = site_query();
        q.body.push_str("(declare-sort GoStr 0)(declare-const lit GoStr)(declare-const s GoStr)(assert (= s lit))");
        q.probes.push("s".into());
        q.string_literals.push(smtenc::StringLiteral {
            name: "lit".into(),
            hex: "61".repeat(1 + MAX_REPLAY_ELEMENTS as usize / 2),
        });
        for name in ["x", "y"] {
            q.replay.push(tminus_ir::ReplayInput {
                name: name.into(),
                value: Ok(tminus_ir::ReplayShape::Scalar(
                    tminus_ir::ReplayScalar::String,
                    smtenc::ProbeId(2),
                )),
            });
        }
        let result = run(&q, Expect::Error, TEST_TIMEOUT);
        let reason = result.replay[&ObligationId(0)].as_ref().as_ref().err();
        assert_eq!(
            reason.map(String::as_str),
            Some("input y: needs more than 65536 materialized elements")
        );
    }

    #[test]
    fn replay_rejects_length_above_capacity() {
        use smtenc::ProbeId;
        let mut q = site_query();
        q.body.push_str("(assert ordinary)(declare-const n Int)(assert (= n 1))(declare-const z Int)(assert (= z 0))(declare-const a (Array Int Int))(assert (= (select a 0) 0))");
        q.probes.extend(["n", "z", "a"].map(str::to_owned));
        q.replay.push(tminus_ir::ReplayInput {
            name: "s".into(),
            value: Ok(tminus_ir::ReplayShape::Slice {
                elem: tminus_ir::ReplayScalar::Int,
                offset: ProbeId(3),
                len: ProbeId(2),
                cap: ProbeId(3),
                backings: vec![tminus_ir::ReplayBacking {
                    object: 0,
                    selected: ProbeId(1),
                    contents: ProbeId(4),
                }],
            }),
        });
        let result = run(&q, Expect::Error, TEST_TIMEOUT);
        let reason = result.replay[&ObligationId(0)].as_ref().as_ref().err();
        assert_eq!(
            reason.map(String::as_str),
            Some("input s: slice length exceeds capacity")
        );
    }

    #[test]
    fn sat_reports_check_before_model_extraction() {
        let stages = std::sync::Mutex::new(Vec::new());
        let result = run_for_spec_with_progress(
            &site_query(),
            Expect::Error,
            TEST_TIMEOUT,
            None,
            None,
            false,
            &|phase| stages.lock().unwrap().push(phase.to_owned()),
        );
        assert!(matches!(result.verdict, Verdict::Unsupported(Some(_))));
        assert_eq!(
            stages.into_inner().unwrap(),
            ["solver.prepare", "solver.check", "solver.witness", "solver"]
        );
    }

    #[test]
    fn reachable_site_survives_model_error() {
        let mut query = site_query();
        query.witnesses[0].values.push(smtenc::WitnessValue {
            name: "missing".into(),
            probe: smtenc::ProbeId(2),
            source: smtenc::WitnessSource::Binding(None),
        });
        let result = run(&query, Expect::Error, TEST_TIMEOUT);
        assert_eq!(result.verdict, Verdict::Unsupported(None));
        assert!(result.witness_error.unwrap().contains("unknown probe 2"));
    }

    #[test]
    fn reachability_timeout_uses_ordinary_counterexample() {
        check_priority(Verdict::Timeout, Verdict::Sat, Verdict::Sat);
    }

    #[test]
    fn ordinary_unsat_preserves_reachability_timeout() {
        check_priority(Verdict::Timeout, Verdict::Unsat, Verdict::Timeout);
    }

    #[test]
    fn proven_sites_are_excluded_from_main_goal() {
        check_priority(Verdict::Unsat, Verdict::Unsat, Verdict::Unsat);
    }

    fn check_priority(priority: Verdict, main: Verdict, expected: Verdict) {
        let q = site_query();
        let mut calls = vec![];
        let (verdict, _) = check_goals(
            &q,
            TEST_TIMEOUT,
            || TEST_TIMEOUT,
            |goal, witnesses, budget| {
                let result = if calls.is_empty() {
                    priority.clone()
                } else {
                    main.clone()
                };
                calls.push((
                    goal.trim().to_owned(),
                    witnesses.iter().map(|w| w.obligation.0).collect::<Vec<_>>(),
                    budget,
                ));
                (result, Ok(Found::default()))
            },
        );
        assert_eq!(verdict, expected);
        assert_eq!(calls.len(), 2);
        assert_eq!(
            calls[1],
            ("(assert (not ordinary))".into(), vec![1], TEST_TIMEOUT)
        );
        assert_eq!(
            calls[0],
            ("(assert (not site))".into(), vec![0], TEST_TIMEOUT / 2)
        );
    }

    #[test]
    fn zero_budget_skips_main_and_premises_without_sites() {
        let mut q = site_query();
        q.witnesses.clear();
        assert_eq!(
            run(&q, Expect::Sat, Duration::ZERO).verdict,
            Verdict::Timeout
        );
        assert_eq!(
            check_body(None, "(assert true)", Duration::ZERO),
            Verdict::Timeout
        );
    }

    #[test]
    fn rechecks_premises_for_unsat_candidates_with_assumptions() {
        // Without assumptions the premises are not rechecked, so `false` stays unsat.
        for (premise, goal, assumptions, verdict) in [
            ("false", "true", vec![AssumptionId(0)], Verdict::Vacuous),
            ("true", "false", vec![AssumptionId(0)], Verdict::Unsat),
            ("true", "true", vec![AssumptionId(0)], Verdict::Sat),
            ("false", "true", vec![], Verdict::Unsat),
        ] {
            let query = SmtQuery {
                string_literals: vec![],
                spec: "vacuity".into(),
                logic: "ALL".into(),
                body: format!("(assert {premise})"),
                goal: format!("(assert {goal})"),
                assumptions,
                witnesses: vec![],
                replay: vec![],
                probes: vec![],
                raws: vec![],
                config: EncoderConfig::default(),
            };
            assert_eq!(run(&query, Expect::Unsat, TEST_TIMEOUT).verdict, verdict);
        }
    }

    #[test]
    fn run_applies_query_logic_and_records_metadata() {
        let ok_query = SmtQuery {
            string_literals: vec![],
            witnesses: vec![],
            replay: vec![],
            probes: vec![],
            spec: "swap_ok".into(),
            logic: "ALL".into(),
            body: "(declare-const x Int)".into(),
            goal: "(assert (not (= x x)))".into(),
            assumptions: vec![AssumptionId(1)],
            raws: vec![RawId(0)],
            config: EncoderConfig { check_safety: true },
        };
        let outcome = run(&ok_query, Expect::Unsat, TEST_TIMEOUT);
        assert_eq!(outcome.verdict, Verdict::Unsat);
        assert!(outcome.raw_smt);

        let missing_witness = SmtQuery {
            goal: "(assert true)".into(),
            probes: vec![],
            ..ok_query
        };
        let outcome = run(&missing_witness, Expect::Sat, TEST_TIMEOUT);
        assert_eq!(outcome.verdict, Verdict::Sat);
        assert_eq!(
            outcome.witness_error.as_deref(),
            Some("spec swap_ok: sat model has no failing obligation")
        );

        let partial = SmtQuery {
            body: "(declare-const h Bool)".into(),
            goal: "(assert (not h))".into(),
            probes: vec!["h".into()],
            witnesses: [0, 1]
                .map(|i| smtenc::Witness {
                    unsupported: false,
                    obligation: ObligationId(i),
                    holds: smtenc::ProbeId(i as usize),
                    values: vec![],
                })
                .into(),
            ..missing_witness
        };
        let outcome = run(&partial, Expect::Sat, TEST_TIMEOUT);
        assert_eq!(outcome.verdict, Verdict::Sat);
        assert!(outcome.witness_error.unwrap().contains("unknown probe 1"));
        assert!(outcome.models.is_empty());

        let restricted_query = SmtQuery {
            string_literals: vec![],
            witnesses: vec![],
            replay: vec![],
            probes: vec![],
            spec: "bv_only".into(),
            logic: "QF_BV".into(),
            body: "(declare-const x Int)".into(),
            goal: "(assert (> x 0))".into(),
            assumptions: vec![],
            raws: vec![],
            config: EncoderConfig { check_safety: true },
        };
        let restricted = run(&restricted_query, Expect::Sat, TEST_TIMEOUT);
        assert!(!restricted.raw_smt);
        assert!(
            matches!(restricted.verdict, Verdict::Error(_)),
            "expected QF_BV logic to reject Int sort, got {:?}",
            restricted.verdict
        );
    }
}
