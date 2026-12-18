//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

mod backend;
mod model;
mod script;

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use smtenc::{EncoderConfig, SmtQuery, Witness, violation_goal};
use tminus_ir::ir::{Expect, Program};
use tminus_ir::{AssumptionId, ObligationId, VerificationConditions};

pub use backend::{Z3_PARAMS, check_body};
pub use script::{CliScript, ScriptError, split_cli_script};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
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

/// Result of one query, collected in spec input order.
#[derive(Debug)]
pub struct SolverOutcome {
    pub spec: String,
    pub models: Models,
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
    let start = Instant::now();
    let (verdict, models) = solve_goal(
        query,
        &query.goal,
        query.witnesses.iter(),
        timeout,
        program,
        source,
    );
    let verdict = if verdict == Verdict::Unsat && !query.assumptions.is_empty() {
        match check_body(
            query.logic(),
            &query.body,
            timeout.saturating_sub(start.elapsed()),
        ) {
            Verdict::Sat => Verdict::Unsat,
            Verdict::Unsat => Verdict::Vacuous,
            other => other,
        }
    } else {
        verdict
    };
    let (models, witness_error) = match models {
        Ok(models) => (models, None),
        Err(err) => (Models::new(), Some(err)),
    };
    let outcome = SolverOutcome {
        models,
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
        scan_remaining(query, timeout, program, start, outcome)
    } else {
        outcome
    }
}

fn solve_goal<'a>(
    query: &SmtQuery,
    goal: &str,
    witnesses: impl Iterator<Item = &'a Witness> + Send + Sync,
    timeout: Duration,
    program: Option<&Program>,
    source: Option<&VerificationConditions>,
) -> (Verdict, Result<Models, String>) {
    let full = format!("{}\n{goal}", query.body);
    let mut models = Ok(Models::new());
    let verdict = backend::solve(
        query.logic(),
        &full,
        timeout,
        source.map(|vc| (vc, query.config)),
        |solver| {
            models = solver
                .get_model()
                .ok_or_else(|| format!("spec {}: Z3 returned sat without a model", query.spec))
                .and_then(|model| model::extract_witnesses(query, witnesses, &model, program));
        },
    );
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
            .filter(|w| !result.models.contains_key(&w.obligation))
            .collect();
        let count = pending.len();
        if count == 0 {
            break None;
        }
        let remaining = timeout.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            break Some((count, "timeout".to_owned()));
        }
        let goal = violation_goal(pending.iter().copied(), &query.probes);
        let (verdict, models) = solve_goal(
            query,
            &goal,
            pending.iter().copied(),
            remaining,
            program,
            None,
        );
        break match verdict {
            Verdict::Unsat => None,
            Verdict::Sat => match models {
                Ok(models) => {
                    result.models.extend(models);
                    continue;
                }
                Err(reason) => Some((count, reason)),
            },
            Verdict::Timeout => Some((count, "timeout".to_owned())),
            Verdict::Unknown(reason) => Some((count, format!("unknown ({reason})"))),
            Verdict::Error(reason) => Some((count, reason)),
            Verdict::Vacuous => unreachable!("follow-up skips the premise recheck"),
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
