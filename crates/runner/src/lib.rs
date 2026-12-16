//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

mod model;
pub mod report;
mod scan;

use std::collections::BTreeMap;
use std::time::{Duration, Instant};

use smtenc::{EncoderConfig, SmtQuery};
use vcgen::ir::Expect;
use vcgen::{AssumptionId, ObligationId};

use scan::{Head, Scanner};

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

/// Result of one query, collected in spec input order.
#[derive(Debug)]
pub struct SolverOutcome {
    pub spec: String,
    pub models: BTreeMap<ObligationId, BTreeMap<String, String>>,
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

/// Rejection reason when validating or splitting an SMT-LIB2 script.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum ScriptError {
    #[error("missing top-level (check-sat)")]
    MissingCheckSat,
    #[error("multiple top-level (check-sat) commands")]
    MultipleCheckSat,
    #[error("(check-sat) must be the final top-level command")]
    TrailingCommands,
    #[error("(check-sat) takes no arguments")]
    MalformedCheckSat,
    #[error("forbidden top-level command: {0}")]
    ForbiddenCommand(String),
    #[error("invalid SMT-LIB2 syntax: {0}")]
    Syntax(&'static str),
}

/// Z3 parameters applied to every query. CLI comparisons pass the same pairs as `key=value`.
pub const Z3_PARAMS: &[(&str, &str)] = &[
    // Reject Bool where Int is expected instead of coercing it to 0 or 1.
    ("smtlib2_compliant", "true"),
];

/// A CLI script split into its optional leading `set-logic` and the body before `(check-sat)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CliScript<'a> {
    pub logic: Option<&'a str>,
    pub body: &'a str,
}

/// Splits a CLI script ending in a single `(check-sat)`. `set-logic` may only come first.
pub fn split_cli_script(script: &str) -> Result<CliScript<'_>, ScriptError> {
    let mut logic = None;
    let mut body_start = 0;
    let mut check_sat = None;

    for (index, cmd) in Scanner::new(script).enumerate() {
        let cmd = cmd?;
        if check_sat.is_some() {
            return Err(if cmd.head == Head::CheckSat {
                ScriptError::MultipleCheckSat
            } else {
                ScriptError::TrailingCommands
            });
        }

        match cmd.head {
            Head::SetLogic if index == 0 => {
                logic = Some(cmd.args);
                body_start = cmd.end;
            }
            Head::CheckSat if cmd.args.is_empty() => check_sat = Some(cmd.start),
            Head::CheckSat => return Err(ScriptError::MalformedCheckSat),
            Head::Body(_) => {}
            head @ (Head::SetLogic | Head::Other(_)) => {
                return Err(ScriptError::ForbiddenCommand(head.to_string()));
            }
        }
    }

    let end = check_sat.ok_or(ScriptError::MissingCheckSat)?;
    Ok(CliScript {
        logic,
        body: &script[body_start..end],
    })
}

/// Loads a body into a fresh Z3 solver for `logic` and checks satisfiability once.
///
/// The timeout bounds only `check()`, unlike the CLI `-T` process limit, so overall deadlines belong to the caller.
pub fn check_body(logic: Option<&str>, body: &str, timeout: Duration) -> Verdict {
    solve(logic, body, timeout, |_| {})
}

fn solve(
    logic: Option<&str>,
    body: &str,
    timeout: Duration,
    on_sat: impl FnOnce(&z3::Solver) + Send + Sync,
) -> Verdict {
    let body_only = Scanner::new(body).try_for_each(|cmd| match cmd?.head {
        Head::Body(_) => Ok(()),
        head => Err(ScriptError::ForbiddenCommand(head.to_string())),
    });

    if let Err(err) = body_only {
        return Verdict::Error(err.to_string());
    }

    let mut cfg = z3::Config::new();
    for (k, v) in Z3_PARAMS {
        cfg.set_param_value(k, v);
    }

    // Z3 treats 0 and u32::MAX as no limit.
    cfg.set_timeout_msec(timeout.as_millis().clamp(1, u128::from(u32::MAX - 1)) as u64);

    z3::with_z3_config(&cfg, || {
        let solver = match logic {
            Some(l) => match z3::Solver::new_for_logic(l) {
                Some(s) => s,
                None => return Verdict::Error(format!("unsupported logic: {l}")),
            },
            None => z3::Solver::new(),
        };

        // The parser applies a logic's sort rules only through `set-logic` in the text.
        let text = match logic {
            Some(l) => format!("(set-logic {l})\n{body}"),
            None => body.to_owned(),
        };
        if let Err(err) = solver.load_smtlib2(text) {
            return Verdict::Error(err.to_string());
        }

        match solver.check() {
            z3::SatResult::Sat => {
                on_sat(&solver);
                Verdict::Sat
            }
            z3::SatResult::Unsat => Verdict::Unsat,
            z3::SatResult::Unknown => {
                let reason = solver.get_reason_unknown().unwrap_or_default();
                match reason.as_str() {
                    "timeout" => Verdict::Timeout,
                    _ => Verdict::Unknown(reason),
                }
            }
        }
    })
}

/// Runs one encoded `SmtQuery` and records elapsed time and metadata.
pub fn run(query: &SmtQuery, expected: Expect, timeout: Duration) -> SolverOutcome {
    run_with_model(query, expected, timeout, None)
}

pub fn run_with_model(
    query: &SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&vcgen::ir::Program>,
) -> SolverOutcome {
    let mut result = solve_with_model(query, expected, timeout, program);
    if result.verdict == Verdict::Unsat && !query.assumptions.is_empty() {
        let start = Instant::now();
        result.verdict = match check_body(
            logic(query),
            &query.body,
            timeout.saturating_sub(result.elapsed),
        ) {
            Verdict::Sat => Verdict::Unsat,
            Verdict::Unsat => Verdict::Vacuous,
            other => other,
        };
        result.elapsed += start.elapsed();
    }
    result
}

fn solve_with_model(
    query: &SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&vcgen::ir::Program>,
) -> SolverOutcome {
    let start = Instant::now();
    let mut models = BTreeMap::new();
    let mut witness_error = None;
    let full = format!("{}\n{}", query.body, query.goal);
    let verdict = solve(logic(query), &full, timeout, |solver| {
        match solver
            .get_model()
            .ok_or_else(|| format!("spec {}: Z3 returned sat without a model", query.spec))
            .and_then(|model| extract_witnesses(query, &model, program))
        {
            Ok(complete) => models = complete,
            Err(reason) => witness_error = Some(reason),
        }
    });

    SolverOutcome {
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
    }
}

/// Search the remaining obligations after each counterexample. Mutually
/// exclusive failures require different models, within one function's budget.
pub fn run_safety_scan(
    query: &mut SmtQuery,
    expected: Expect,
    timeout: Duration,
    program: Option<&vcgen::ir::Program>,
) -> SolverOutcome {
    let start = Instant::now();
    let mut result = run_with_model(query, expected, timeout, program);
    if result.verdict == Verdict::Sat && result.witness_error.is_none() {
        // A counterexample proved the premises satisfiable, so follow-ups skip the vacuity recheck.
        let unchecked = loop {
            query
                .witnesses
                .retain(|w| !result.models.contains_key(&w.obligation));
            if query.witnesses.is_empty() {
                break None;
            }
            let remaining = timeout.saturating_sub(start.elapsed());
            if remaining.is_zero() {
                break Some("timeout".to_owned());
            }
            query.goal = smtenc::violation_goal(&query.witnesses, &query.probes);
            let next = solve_with_model(query, expected, remaining, program);
            break match next.verdict {
                Verdict::Unsat => None,
                Verdict::Sat if next.witness_error.is_none() => {
                    result.models.extend(next.models);
                    continue;
                }
                Verdict::Sat => next.witness_error,
                Verdict::Timeout => Some("timeout".to_owned()),
                Verdict::Unknown(reason) => Some(format!("unknown ({reason})")),
                Verdict::Error(reason) => Some(reason),
                Verdict::Vacuous => unreachable!("follow-up skips the premise recheck"),
            };
        };
        if let Some(reason) = unchecked {
            result.solver_note = Some(format!(
                "{} obligations unchecked after {reason}",
                query.witnesses.len()
            ));
        }
    }
    result.elapsed = start.elapsed();
    result
}

fn logic(query: &SmtQuery) -> Option<&str> {
    Some(query.logic.as_str()).filter(|l| !l.is_empty())
}

fn extract_witnesses(
    query: &SmtQuery,
    model: &z3::Model,
    program: Option<&vcgen::ir::Program>,
) -> Result<BTreeMap<ObligationId, BTreeMap<String, String>>, String> {
    let mut models = BTreeMap::new();
    let declarations: BTreeMap<_, _> = model
        .iter()
        .filter(|d| d.arity() == 0)
        .map(|d| (d.name(), d))
        .collect();
    let eval = |i: usize| {
        let name = query
            .probes
            .get(i)
            .ok_or_else(|| format!("spec {}: unknown probe {i}", query.spec))?;
        declarations
            .get(name)
            .and_then(|d| model.get_const_interp(&d.apply(&[])))
            .ok_or_else(|| format!("spec {}: missing model declaration {name}", query.spec))
    };
    let boolean = |i| {
        eval(i)?.as_bool().and_then(|b| b.as_bool()).ok_or_else(|| {
            format!(
                "spec {}: model did not determine an obligation or call guard",
                query.spec
            )
        })
    };
    let printer = program.map(|p| model::Printer::new(p, model, query));
    for w in &query.witnesses {
        if boolean(w.holds)? {
            continue;
        }
        let mut values = BTreeMap::new();
        for value in &w.values {
            if let Some(g) = value.guard
                && !boolean(g)?
            {
                continue;
            }
            let ast = eval(value.probe)?;
            let rendered = match (&printer, value.ty, &value.slice) {
                (Some(printer), Some(ty), Some(slice)) => {
                    if boolean(slice.non_nil)? {
                        let len = eval(slice.len)?
                            .as_int()
                            .and_then(|i| i.as_u64())
                            .ok_or("invalid model slice length")?;
                        printer.slice(ty, len, &ast)?
                    } else {
                        "nil".into()
                    }
                }
                (Some(printer), Some(ty), None) => {
                    printer.value(ty, &ast, value.guard.is_some())?
                }
                _ => ast.to_string(),
            };
            values.insert(value.name.clone(), rendered);
        }
        if printer.is_some() {
            for witness in &w.values {
                let Some((name, call)) = witness.name.split_once(" (type tag)") else {
                    continue;
                };
                let key = format!("{name}{call}");
                let payload_key = format!("{name} (payload){call}");
                if let Some(mut rendered) = values.remove(&witness.name) {
                    if rendered.ends_with("(…)")
                        && let Some(payload) = values.remove(&payload_key)
                    {
                        rendered = rendered.replace("(…)", &format!("({payload})"));
                    }
                    values.insert(key, rendered);
                }
            }
        }
        models.insert(w.obligation, values);
    }
    if models.is_empty() {
        return Err(format!(
            "spec {}: sat model has no failing obligation",
            query.spec
        ));
    }
    Ok(models)
}

#[cfg(test)]
mod tests {
    use vcgen::RawId;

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
                config: EncoderConfig { check_safety: true },
            };
            assert_eq!(run(&query, Expect::Unsat, TEST_TIMEOUT).verdict, verdict);
        }
    }

    #[test]
    fn split_strips_single_final_check_sat() {
        let script = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";
        assert_eq!(
            split_cli_script(script),
            Ok(CliScript {
                logic: Some("ALL"),
                body: "\n(declare-const x Int)\n(assert (> x 0))\n",
            })
        );
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(set-logic ALL)\n(check-sat)\n"),
            Err(ScriptError::ForbiddenCommand("set-logic".into()))
        );
    }

    #[test]
    fn split_rejects_missing_multiple_and_non_final_check_sat() {
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(assert (> x 0))\n"),
            Err(ScriptError::MissingCheckSat)
        );
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(check-sat)\n(check-sat)\n"),
            Err(ScriptError::MultipleCheckSat)
        );
        assert_eq!(
            split_cli_script("(declare-const x Int)\n(check-sat)\n(assert (> x 0))\n"),
            Err(ScriptError::TrailingCommands)
        );
        assert_eq!(
            split_cli_script("(declare-const b Bool)\n(check-sat b)\n"),
            Err(ScriptError::MalformedCheckSat)
        );
    }

    #[test]
    fn split_ignores_check_sat_in_comments_strings_and_quoted_symbols() {
        let only_decoy = concat!(
            "; (check-sat)\n",
            "(declare-const |(check-sat)| String)\n",
            "(assert (= |(check-sat)| \"(check-sat) \"\"(check-sat)\"\"\"))\n",
        );
        assert_eq!(
            split_cli_script(only_decoy),
            Err(ScriptError::MissingCheckSat)
        );

        let with_final = format!("{only_decoy}(check-sat)\n");
        let split = split_cli_script(&with_final).unwrap();
        assert_eq!(split.body, only_decoy);
    }

    #[test]
    fn split_rejects_output_and_control_commands() {
        for cmd in [
            "(get-model)",
            "(check-sat-assuming (true))",
            "(|get-model|)",
        ] {
            let script = format!("(declare-const x Int)\n{cmd}\n(check-sat)\n");
            assert!(
                matches!(
                    split_cli_script(&script),
                    Err(ScriptError::ForbiddenCommand(_))
                ),
                "expected {cmd} to be rejected"
            );
        }
    }

    #[test]
    fn check_body_rejects_wrong_sort_without_checking() {
        let verdict = check_body(
            None,
            "(declare-const x Int) (assert (= x true))",
            TEST_TIMEOUT,
        );
        assert!(
            matches!(verdict, Verdict::Error(ref msg) if !msg.is_empty()),
            "expected Verdict::Error for wrong sort, got {verdict:?}"
        );
    }

    #[test]
    fn check_body_rejects_set_logic_in_body() {
        assert!(matches!(
            check_body(
                None,
                "(set-logic QF_BV) (declare-const x Int)",
                TEST_TIMEOUT
            ),
            Verdict::Error(_)
        ));
    }

    #[test]
    fn short_timeout_preserves_reason() {
        // Unsat after about 7s of search, so a 1ms limit always fires in check().
        let mut body = String::new();
        for i in 0..18 {
            body += &format!("(declare-const x{i} (_ BitVec 64))\n");
        }
        for i in 0..16 {
            let (j, k) = (i + 1, i + 2);
            body += &format!("(assert (= (bvmul x{i} x{j}) #x0000000000000001))\n");
            body += &format!("(assert (= (bvadd (bvmul x{i} x{i}) (bvmul x{j} x{j})) x{k}))\n");
        }
        match check_body(None, &body, Duration::from_millis(1)) {
            Verdict::Timeout => {}
            Verdict::Unknown(reason) => assert!(!reason.is_empty()),
            other => panic!("expected Timeout or Unknown with a reason, got {other:?}"),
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
                    holds: i as usize,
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
