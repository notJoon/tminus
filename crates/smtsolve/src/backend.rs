//! Configure a fresh Z3 solver for each check.
use crate::{Verdict, script::validate_body};
use std::time::Duration;

/// Z3 parameters applied to every query. CLI comparisons pass the same pairs as `key=value`.
pub const Z3_PARAMS: &[(&str, &str)] = &[
    // Reject Bool where Int is expected instead of coercing it to 0 or 1.
    ("smtlib2_compliant", "true"),
];

/// Loads a body into a fresh Z3 solver for `logic` and checks satisfiability once.
///
/// The timeout bounds only `check()`, unlike the CLI `-T` process limit, so overall deadlines belong to the caller.
pub fn check_body(logic: Option<&str>, body: &str, timeout: Duration) -> Verdict {
    solve(logic, body, timeout, None, &|_| {}, |_| {})
}

pub(super) fn solve(
    logic: Option<&str>,
    body: &str,
    timeout: Duration,
    source: Option<(&tminus_ir::VerificationConditions, smtenc::EncoderConfig)>,
    progress: &(impl Fn(&str) + Sync),
    on_sat: impl FnOnce(&z3::Solver) + Send + Sync,
) -> Verdict {
    progress("solver.prepare");
    if timeout.is_zero() {
        return Verdict::Timeout;
    }
    if let Err(err) = validate_body(body) {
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
            if let Some((vc, config)) = source
                && let Some(detail) = predicate_error(vc, config, logic)
            {
                return Verdict::Error(detail);
            }
            return Verdict::Error(err.to_string());
        }

        progress("solver.check");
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

fn predicate_error(
    vc: &tminus_ir::VerificationConditions,
    config: smtenc::EncoderConfig,
    logic: Option<&str>,
) -> Option<String> {
    let checks = smtenc::predicate_checks(vc, config).ok()?;
    let mut script = logic.map_or_else(String::new, |l| format!("(set-logic {l})\n"));
    validate_body(&checks.declarations).ok()?;
    script.push_str(&checks.declarations);
    z3::Solver::new().load_smtlib2(script.as_str()).ok()?;
    let prefix = script.len();
    for (id, assertion) in checks.predicates {
        validate_body(&assertion).ok()?;
        script.truncate(prefix);
        script.push_str(&assertion);
        if let Err(err) = z3::Solver::new().load_smtlib2(script.as_str()) {
            let raw = vc.raw(id)?;
            let path = raw.origin.spec.as_ref()?;
            return Some(format!(
                "{}:{}: {}: {err}",
                path.spec,
                path.field,
                smtenc::predicate_preview(&raw.text)
            ));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn check_body_rejects_wrong_sort_without_checking() {
        let verdict = check_body(
            None,
            "(declare-const x Int) (assert (= x true))",
            Duration::from_secs(5),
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
                Duration::from_secs(5)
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
}
