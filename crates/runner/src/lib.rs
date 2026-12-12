//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

pub mod report;
mod scan;

use std::collections::BTreeMap;
use std::time::{Duration, Instant};
use z3::ast::Ast;

use smtenc::{EncoderConfig, SmtQuery};
use vcgen::ir::Expect;
use vcgen::{AssumptionId, ObligationId};

use scan::{Head, Scanner};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    Unsat,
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
    solve(logic, body, timeout, None, |_, _| Ok(()))
}

fn solve(
    logic: Option<&str>,
    body: &str,
    timeout: Duration,
    query: Option<&SmtQuery>,
    on_sat: impl FnOnce(&z3::Model, &[z3::ast::Bool]) -> Result<(), String> + Send + Sync,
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
        let mut text = match logic {
            Some(l) => format!("(set-logic {l})\n{body}"),
            None => body.to_owned(),
        };
        let probes = query.map_or(&[][..], |q| q.probes.as_slice());
        if let Some(q) = query {
            use std::fmt::Write;
            let base = "$witness.";
            let extra = body
                .match_indices(base)
                .map(|(i, _)| {
                    1 + body[i + base.len()..]
                        .bytes()
                        .take_while(|&b| b == b'$')
                        .count()
                })
                .max()
                .unwrap_or(0);
            let prefix = format!("{base}{}", "$".repeat(extra));
            let flags: std::collections::HashSet<_> = q
                .witnesses
                .iter()
                .flat_map(|w| {
                    std::iter::once(w.holds).chain(w.values.iter().filter_map(|v| v.guard))
                })
                .collect();
            for (i, expr) in probes.iter().enumerate() {
                if flags.contains(&i) {
                    // A quantified predicate need not simplify to a literal under Model::eval.
                    writeln!(
                        text,
                        "(declare-const {prefix}{i} Bool)\n(assert (= {prefix}{i} {expr}))"
                    )
                    .unwrap();
                } else {
                    // Keep the parsed value expression available in the same solver context.
                    writeln!(text, "(assert (let ((v {expr})) (= v v)))").unwrap();
                }
            }
        }
        if let Err(err) = solver.load_smtlib2(text) {
            return Verdict::Error(err.to_string());
        }

        match solver.check() {
            z3::SatResult::Sat => {
                if !probes.is_empty() {
                    let Some(model) = solver.get_model() else {
                        return Verdict::Error("Z3 returned sat without a model".into());
                    };
                    let assertions = solver.get_assertions();
                    let Some(start) = assertions.len().checked_sub(probes.len()) else {
                        return Verdict::Error("Z3 omitted model expressions".into());
                    };
                    if let Err(reason) = on_sat(&model, &assertions[start..]) {
                        return Verdict::Error(reason);
                    }
                }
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
    let start = Instant::now();
    let logic = Some(query.logic.as_str()).filter(|l| !l.is_empty());
    let mut models = BTreeMap::new();
    let verdict = solve(logic, &query.body, timeout, Some(query), |model, probes| {
        let eval = |i: usize| {
            probes
                .get(i)
                .and_then(|eq| eq.nth_child(0))
                .and_then(|arg| model.eval(&arg, true))
                .ok_or_else(|| format!("spec {}: model expression unavailable", query.spec))
        };
        let boolean = |i| {
            eval(i)?.as_bool().and_then(|b| b.as_bool()).ok_or_else(|| {
                format!(
                    "spec {}: model did not determine an obligation or call guard",
                    query.spec
                )
            })
        };
        for (w, &id) in query.witnesses.iter().zip(&query.obligations) {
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
                values.insert(value.name.clone(), eval(value.probe)?.to_string());
            }
            models.insert(id, values);
        }
        if models.is_empty() {
            return Err(format!(
                "spec {}: sat model has no failing obligation",
                query.spec
            ));
        }
        Ok(())
    });
    SolverOutcome {
        models,
        spec: query.spec.clone(),
        verdict,
        expected,
        obligations: query.obligations.clone(),
        assumptions: query.assumptions.clone(),
        config: query.config,
        raw_smt: !query.raws.is_empty(),
        elapsed: start.elapsed(),
    }
}

#[cfg(test)]
mod tests {
    use vcgen::RawId;

    use super::*;

    const TEST_TIMEOUT: Duration = Duration::from_secs(5);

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
            witnesses: vec![],
            probes: vec![],
            spec: "swap_ok".into(),
            logic: "ALL".into(),
            body: "(declare-const x Int) (assert (not (= x x)))".into(),
            obligations: vec![ObligationId(0)],
            assumptions: vec![AssumptionId(1)],
            raws: vec![RawId(0)],
            config: EncoderConfig {
                use_bounds: true,
                check_safety: true,
            },
        };
        let outcome = run(&ok_query, Expect::Unsat, TEST_TIMEOUT);
        assert_eq!(outcome.verdict, Verdict::Unsat);
        assert!(outcome.raw_smt);

        let missing_witness = SmtQuery {
            body: "(assert true)".into(),
            probes: vec!["true".into()],
            ..ok_query
        };
        assert_eq!(
            run(&missing_witness, Expect::Sat, TEST_TIMEOUT).verdict,
            Verdict::Error("spec swap_ok: sat model has no failing obligation".into())
        );

        let restricted_query = SmtQuery {
            witnesses: vec![],
            probes: vec![],
            spec: "bv_only".into(),
            logic: "QF_BV".into(),
            body: "(declare-const x Int) (assert (> x 0))".into(),
            obligations: vec![],
            assumptions: vec![],
            raws: vec![],
            config: EncoderConfig {
                use_bounds: false,
                check_safety: true,
            },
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
