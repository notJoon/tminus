//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

use std::fmt;
use std::time::{Duration, Instant};

use smtenc::{EncoderConfig, SmtQuery};
use vcgen::ir::Expect;
use vcgen::{AssumptionId, ObligationId};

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
    pub verdict: Verdict,
    pub expected: Expect,
    pub obligations: Vec<ObligationId>,
    pub assumptions: Vec<AssumptionId>,
    pub config: EncoderConfig,
    pub raw_smt: bool,
    pub elapsed: Duration,
}

/// Rejection reason when validating or splitting an SMT-LIB2 script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScriptError {
    MissingCheckSat,
    MultipleCheckSat,
    TrailingCommands,
    MalformedCheckSat,
    ForbiddenCommand(String),
    Syntax(&'static str),
}

impl fmt::Display for ScriptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ScriptError::MissingCheckSat => f.write_str("missing top-level (check-sat)"),
            ScriptError::MultipleCheckSat => f.write_str("multiple top-level (check-sat) commands"),
            ScriptError::TrailingCommands => {
                f.write_str("(check-sat) must be the final top-level command")
            }
            ScriptError::MalformedCheckSat => f.write_str("(check-sat) takes no arguments"),
            ScriptError::ForbiddenCommand(cmd) => {
                write!(f, "forbidden top-level command: {cmd}")
            }
            ScriptError::Syntax(msg) => write!(f, "invalid SMT-LIB2 syntax: {msg}"),
        }
    }
}

impl std::error::Error for ScriptError {}

/// Z3 parameters applied to every query. CLI comparisons pass the same pairs as `key=value`.
pub const Z3_PARAMS: &[(&str, &str)] = &[
    // Reject Bool where Int is expected instead of coercing it to 0 or 1.
    ("smtlib2_compliant", "true"),
];

/// Commands a body may contain. Z3 silently ignores or resets on anything else.
const BODY_COMMANDS: &[&str] = &[
    "assert",
    "declare-const",
    "declare-datatype",
    "declare-datatypes",
    "declare-fun",
    "declare-sort",
    "define-const",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "define-sort",
    "set-info",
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
    let mut first = true;
    scan_top_commands(script, |cmd| {
        let is_first = std::mem::replace(&mut first, false);
        if check_sat.is_some() {
            return Err(if cmd.head == "check-sat" {
                ScriptError::MultipleCheckSat
            } else {
                ScriptError::TrailingCommands
            });
        }
        match cmd.head {
            "set-logic" if is_first => {
                logic = Some(cmd.args);
                body_start = cmd.end;
            }
            "check-sat" if cmd.args.is_empty() => check_sat = Some(cmd.start),
            "check-sat" => return Err(ScriptError::MalformedCheckSat),
            head => check_body_command(head)?,
        }
        Ok(())
    })?;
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
    if let Err(err) = scan_top_commands(body, |cmd| check_body_command(cmd.head)) {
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
            z3::SatResult::Sat => Verdict::Sat,
            z3::SatResult::Unsat => Verdict::Unsat,
            z3::SatResult::Unknown => {
                let reason = solver.get_reason_unknown().unwrap_or_default();
                if reason == "timeout" {
                    Verdict::Timeout
                } else {
                    Verdict::Unknown(reason)
                }
            }
        }
    })
}

/// Runs one encoded `SmtQuery` and records elapsed time and metadata.
pub fn run(query: &SmtQuery, expected: Expect, timeout: Duration) -> SolverOutcome {
    let start = Instant::now();
    let logic = Some(query.logic.as_str()).filter(|l| !l.is_empty());
    let verdict = check_body(logic, &query.body, timeout);
    SolverOutcome {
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

fn check_body_command(head: &str) -> Result<(), ScriptError> {
    if BODY_COMMANDS.contains(&head) {
        Ok(())
    } else {
        Err(ScriptError::ForbiddenCommand(head.to_string()))
    }
}

struct TopCommand<'a> {
    start: usize,
    end: usize,
    head: &'a str,
    /// Trimmed text between the head and the closing parenthesis.
    args: &'a str,
}

fn is_delimiter(b: u8) -> bool {
    matches!(
        b,
        b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' | b'"' | b'|'
    )
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' => i += 1,
            b';' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            _ => break,
        }
    }
    i
}

/// Returns the end of the string literal, quoted symbol or atom starting at `i`.
fn scan_token(bytes: &[u8], mut i: usize) -> Result<usize, ScriptError> {
    match bytes.get(i) {
        Some(b'"') => {
            i += 1;
            while i < bytes.len() {
                if bytes[i] != b'"' {
                    i += 1;
                } else if bytes.get(i + 1) == Some(&b'"') {
                    i += 2;
                } else {
                    return Ok(i + 1);
                }
            }
            Err(ScriptError::Syntax("unterminated string literal"))
        }
        Some(b'|') => {
            i += 1;
            while i < bytes.len() {
                match bytes[i] {
                    // SMT-LIB 2.6 forbids it, while Z3 reads it as an escape.
                    b'\\' => return Err(ScriptError::Syntax("backslash in quoted symbol")),
                    b'|' => return Ok(i + 1),
                    _ => i += 1,
                }
            }
            Err(ScriptError::Syntax("unterminated quoted symbol"))
        }
        _ => {
            while i < bytes.len() && !is_delimiter(bytes[i]) {
                i += 1;
            }
            Ok(i)
        }
    }
}

fn scan_top_commands<'a>(
    text: &'a str,
    mut on_cmd: impl FnMut(TopCommand<'a>) -> Result<(), ScriptError>,
) -> Result<(), ScriptError> {
    let bytes = text.as_bytes();
    let mut i = skip_ws_and_comments(bytes, 0);
    while i < bytes.len() {
        if bytes[i] != b'(' {
            return Err(ScriptError::Syntax("top-level item must be a command list"));
        }
        let start = i;
        let head_start = skip_ws_and_comments(bytes, i + 1);
        let head_end = scan_token(bytes, head_start)?;
        if head_end == head_start {
            return Err(ScriptError::Syntax("command head must be a symbol"));
        }

        let mut depth = 1usize;
        i = head_end;
        let args_end = loop {
            i = skip_ws_and_comments(bytes, i);
            match bytes.get(i) {
                None => return Err(ScriptError::Syntax("unclosed parenthesis")),
                Some(b'(') => {
                    depth += 1;
                    i += 1;
                }
                Some(b')') => {
                    depth -= 1;
                    i += 1;
                    if depth == 0 {
                        break i - 1;
                    }
                }
                Some(_) => i = scan_token(bytes, i)?,
            }
        };

        on_cmd(TopCommand {
            start,
            end: i,
            head: &text[head_start..head_end],
            args: text[head_end..args_end].trim(),
        })?;
        i = skip_ws_and_comments(bytes, i);
    }
    Ok(())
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
            "(get-value (x))",
            "(echo \"sat\")",
            "(push 1)",
            "(pop 1)",
            "(exit)",
            "(reset)",
            "(reset-assertions)",
            "(check-sat-assuming (true))",
            "(|get-model|)",
        ] {
            let before = format!("(declare-const x Int)\n{cmd}\n(check-sat)\n");
            assert!(
                matches!(
                    split_cli_script(&before),
                    Err(ScriptError::ForbiddenCommand(_))
                ),
                "expected {cmd} before check-sat to be rejected"
            );

            let after = format!("(declare-const x Int)\n(check-sat)\n{cmd}\n");
            assert!(
                split_cli_script(&after).is_err(),
                "expected {cmd} after check-sat to be rejected"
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
    fn check_body_rejects_undeclared_symbol_without_checking() {
        let verdict = check_body(None, "(assert (= undeclared_var 42))", TEST_TIMEOUT);
        assert!(
            matches!(verdict, Verdict::Error(ref msg) if !msg.is_empty()),
            "expected Verdict::Error for undeclared symbol, got {verdict:?}"
        );
    }

    #[test]
    fn check_body_solves_simple_sat_and_unsat() {
        assert_eq!(
            check_body(None, "(declare-const x Int) (assert (> x 0))", TEST_TIMEOUT),
            Verdict::Sat
        );
        assert_eq!(
            check_body(
                None,
                "(declare-const x Int) (assert (and (> x 0) (< x 0)))",
                TEST_TIMEOUT
            ),
            Verdict::Unsat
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
            spec: "swap_ok".into(),
            logic: "ALL".into(),
            body: "(declare-const x Int) (assert (not (= x x)))".into(),
            obligations: vec![ObligationId(0)],
            assumptions: vec![AssumptionId(1)],
            raws: vec![RawId(0)],
            config: EncoderConfig { use_bounds: true },
        };
        let outcome = run(&ok_query, Expect::Unsat, TEST_TIMEOUT);
        assert_eq!(outcome.spec, "swap_ok");
        assert_eq!(outcome.verdict, Verdict::Unsat);
        assert_eq!(outcome.expected, Expect::Unsat);
        assert_eq!(outcome.obligations, vec![ObligationId(0)]);
        assert_eq!(outcome.assumptions, vec![AssumptionId(1)]);
        assert_eq!(outcome.config, EncoderConfig { use_bounds: true });
        assert!(outcome.raw_smt);

        let restricted_query = SmtQuery {
            spec: "bv_only".into(),
            logic: "QF_BV".into(),
            body: "(declare-const x Int) (assert (> x 0))".into(),
            obligations: vec![],
            assumptions: vec![],
            raws: vec![],
            config: EncoderConfig { use_bounds: false },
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
