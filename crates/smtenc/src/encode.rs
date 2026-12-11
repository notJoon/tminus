//! Encoding of verification conditions into SMT-LIB2 text.

use std::collections::HashMap;
use std::fmt::Write;

use num_bigint::{BigInt, Sign};
use vcgen::term::{Term, TermId, TermOp, Ty};
use vcgen::{AssumptionId, ObligationId, RawId, VerificationConditions};

use crate::{EncodeError, Encoder, EncoderConfig, Repr, SmtQuery};

/// Encodes `vc` into an SMT-LIB2 query body under logic `ALL`.
pub fn encode(vc: &VerificationConditions, config: EncoderConfig) -> Result<SmtQuery, EncodeError> {
    let mut state = EncodeState {
        vc,
        enc: Encoder {
            config,
            bounds: HashMap::new(),
            memo: HashMap::new(),
            decls: Vec::new(),
        },
        raw_bindings: HashMap::new(),
    };

    let assumptions = vc
        .assumptions
        .iter()
        .map(|a| state.encode_term(a.term))
        .collect::<Result<Vec<_>, _>>()?;

    let mut ob_exprs = Vec::with_capacity(vc.obligations.len());
    for ob in &vc.obligations {
        let pred = state.encode_term(ob.predicate)?;
        if matches!(state.term_at(ob.guard)?.op, TermOp::Bool(true)) {
            ob_exprs.push(pred);
        } else {
            let guard = state.encode_term(ob.guard)?;
            ob_exprs.push(format!("(=> {guard} {pred})"));
        }
    }

    // Declarations come first because raw encoding appends define-funs while
    // the asserts above are built.
    let mut body = String::new();
    for decl in &state.enc.decls {
        writeln!(body, "{decl}").unwrap();
    }
    for expr in &assumptions {
        writeln!(body, "(assert {expr})").unwrap();
    }
    writeln!(body, "(assert (not {}))", nary("and", "true", ob_exprs)).unwrap();

    Ok(SmtQuery {
        spec: vc.spec.clone(),
        logic: "ALL".into(),
        body,
        obligations: (0..vc.obligations.len())
            .map(|i| ObligationId(i as u32))
            .collect(),
        assumptions: (0..vc.assumptions.len())
            .map(|i| AssumptionId(i as u32))
            .collect(),
        raws: (0..vc.raws.len()).map(|i| RawId(i as u32)).collect(),
        config,
    })
}

struct EncodeState<'a> {
    vc: &'a VerificationConditions,
    enc: Encoder,
    raw_bindings: HashMap<String, TermId>,
}

impl<'a> EncodeState<'a> {
    fn term_at(&self, id: TermId) -> Result<&'a Term, EncodeError> {
        self.vc
            .terms
            .get_index(id.0 as usize)
            .ok_or_else(|| EncodeError::InvalidVc(format!("TermId {} out of range", id.0)))
    }

    fn encode_term(&mut self, id: TermId) -> Result<String, EncodeError> {
        if let Some(cached) = self.enc.memo.get(&(id, Repr::Natural)) {
            return Ok(cached.clone());
        }

        let term = self.term_at(id)?;
        let expr = match &term.op {
            TermOp::Int(n) => encode_int_literal(n, &term.ty)?,
            TermOp::Bool(b) => b.to_string(),

            TermOp::Not => {
                let [a] = self.encode_fixed::<1>(&term.args)?;
                format!("(not {a})")
            }
            TermOp::And => nary("and", "true", self.encode_many(&term.args)?),
            TermOp::Or => nary("or", "false", self.encode_many(&term.args)?),
            TermOp::Ite => {
                let [c, t, e] = self.encode_fixed::<3>(&term.args)?;
                format!("(ite {c} {t} {e})")
            }
            TermOp::Implies | TermOp::Eq | TermOp::Lt | TermOp::Le => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                format!("({} {a} {b})", smt_symbol(&term.op))
            }

            // Arithmetic wraps once at the result type, whatever the op.
            TermOp::Add | TermOp::Sub | TermOp::Mul | TermOp::Neg => {
                let args = self.encode_many(&term.args)?;
                let want = if term.op == TermOp::Neg { 1 } else { 2 };
                if args.len() != want {
                    return Err(arity_error(want, args.len()));
                }
                let expr = format!("({} {})", smt_symbol(&term.op), args.join(" "));
                wrap_for_type(expr, &term.ty)?
            }

            TermOp::Raw(raw_id) => self.encode_raw(*raw_id, &term.args)?,

            other => return Err(EncodeError::Unsupported(format!("term op {other:?}"))),
        };

        self.enc.memo.insert((id, Repr::Natural), expr.clone());
        Ok(expr)
    }

    fn encode_many(&mut self, args: &[TermId]) -> Result<Vec<String>, EncodeError> {
        args.iter().map(|&a| self.encode_term(a)).collect()
    }

    fn encode_fixed<const N: usize>(
        &mut self,
        args: &[TermId],
    ) -> Result<[String; N], EncodeError> {
        if args.len() != N {
            return Err(arity_error(N, args.len()));
        }
        Ok(self
            .encode_many(args)?
            .try_into()
            .expect("length checked above"))
    }

    fn encode_raw(&mut self, raw_id: RawId, args: &[TermId]) -> Result<String, EncodeError> {
        let raw =
            self.vc.raws.get(raw_id.0 as usize).ok_or_else(|| {
                EncodeError::InvalidVc(format!("RawId {} out of range", raw_id.0))
            })?;
        if raw.binds.len() != args.len() {
            return Err(EncodeError::InvalidVc(format!(
                "raw bind count {} does not match arg count {}",
                raw.binds.len(),
                args.len()
            )));
        }

        let mut encoded_binds = Vec::with_capacity(args.len());
        for &arg_id in args {
            let sort = smt_sort(&self.term_at(arg_id)?.ty)?;
            let expr = self.encode_term(arg_id)?;
            encoded_binds.push((arg_id, sort, expr));
        }

        for (name, (arg_id, sort, expr)) in raw.binds.iter().zip(encoded_binds) {
            if !is_valid_smt_ident(name) {
                return Err(EncodeError::InvalidBindingName(name.clone()));
            }
            match self.raw_bindings.get(name) {
                Some(&prev) if prev == arg_id => {}
                Some(_) => {
                    return Err(EncodeError::ConflictingBinding { name: name.clone() });
                }
                None => {
                    self.raw_bindings.insert(name.clone(), arg_id);
                    self.enc
                        .decls
                        .push(format!("(define-fun {name} () {sort} {expr})"));
                }
            }
        }
        Ok(raw.text.clone())
    }
}

fn arity_error(want: usize, got: usize) -> EncodeError {
    EncodeError::InvalidVc(format!("expected {want} term arguments, got {got}"))
}

/// Folds `args` under an associative `op` whose identity is `unit`.
fn nary(op: &str, unit: &str, mut args: Vec<String>) -> String {
    match args.len() {
        0 => unit.to_owned(),
        1 => args.pop().unwrap(),
        _ => format!("({op} {})", args.join(" ")),
    }
}

fn smt_symbol(op: &TermOp) -> &'static str {
    match op {
        TermOp::Implies => "=>",
        TermOp::Eq => "=",
        TermOp::Lt => "<",
        TermOp::Le => "<=",
        TermOp::Add => "+",
        TermOp::Sub | TermOp::Neg => "-",
        TermOp::Mul => "*",
        other => unreachable!("no SMT symbol for {other:?}"),
    }
}

fn smt_sort(ty: &Ty) -> Result<&'static str, EncodeError> {
    match ty {
        Ty::Bool => Ok("Bool"),
        Ty::Int { .. } | Ty::MathInt => Ok("Int"),
        other => Err(EncodeError::Unsupported(format!("SMT sort for {other:?}"))),
    }
}

fn format_bigint(n: &BigInt) -> String {
    if n.sign() == Sign::Minus {
        format!("(- {})", n.magnitude())
    } else {
        n.to_string()
    }
}

/// Returns 2^bits and 2^(bits-1), the modulus and half range of a `bits` wide integer.
fn int_range(bits: u16) -> Result<(BigInt, BigInt), EncodeError> {
    if bits == 0 {
        return Err(EncodeError::InvalidVc("zero-width integer type".into()));
    }
    let modulus = BigInt::from(1u8) << usize::from(bits);
    let half = BigInt::from(1u8) << usize::from(bits - 1);
    Ok((modulus, half))
}

fn encode_int_literal(n: &BigInt, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(format_bigint(n)),
        Ty::Int { bits, signed } => {
            let (modulus, half) = int_range(*bits)?;
            let in_range = if *signed {
                *n >= -&half && *n < half
            } else {
                *n >= BigInt::ZERO && *n < modulus
            };
            let lit = format_bigint(n);
            if in_range {
                Ok(lit)
            } else {
                wrap_int(&lit, *bits, *signed)
            }
        }
        other => Err(EncodeError::InvalidVc(format!(
            "int literal has non-int type {other:?}"
        ))),
    }
}

fn wrap_for_type(expr: String, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(expr),
        Ty::Int { bits, signed } => wrap_int(&expr, *bits, *signed),
        other => Err(EncodeError::InvalidVc(format!(
            "arithmetic result has non-int type {other:?}"
        ))),
    }
}

fn wrap_int(expr: &str, bits: u16, signed: bool) -> Result<String, EncodeError> {
    let (modulus, half) = int_range(bits)?;
    if signed {
        Ok(format!("(- (mod (+ {expr} {half}) {modulus}) {half})"))
    } else {
        Ok(format!("(mod {expr} {modulus})"))
    }
}

fn is_valid_smt_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes[0].is_ascii_digit() {
        return false;
    }
    bytes.iter().copied().all(|b| {
        b.is_ascii_alphanumeric()
            || matches!(
                b,
                b'~' | b'!'
                    | b'@'
                    | b'$'
                    | b'%'
                    | b'^'
                    | b'&'
                    | b'*'
                    | b'_'
                    | b'-'
                    | b'+'
                    | b'='
                    | b'<'
                    | b'>'
                    | b'.'
                    | b'?'
                    | b'/'
            )
    })
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;
    use vcgen::ir::{FuncId, StmtId};
    use vcgen::term::{TermOp, TermTable, Ty, intern};
    use vcgen::{Obligation, ObligationKind, Origin, RawId, RawSmt, VerificationConditions};

    use super::*;

    const CFG: EncoderConfig = EncoderConfig { use_bounds: false };
    const I64: Ty = Ty::Int {
        bits: 64,
        signed: true,
    };

    fn dummy_origin() -> Origin {
        Origin {
            func: FuncId(0),
            stmt: StmtId(0),
            span: None,
            spec: None,
        }
    }

    fn int(terms: &mut TermTable, v: i64) -> TermId {
        intern(terms, TermOp::Int(BigInt::from(v)), I64, vec![])
    }

    fn post(guard: TermId, predicate: TermId) -> Obligation {
        Obligation {
            kind: ObligationKind::Postcondition,
            guard,
            predicate,
            origin: dummy_origin(),
        }
    }

    fn raw(text: &str, bind: &str) -> RawSmt {
        RawSmt {
            text: text.into(),
            binds: vec![bind.into()],
            origin: dummy_origin(),
        }
    }

    #[test]
    fn signed_64_bit_sub_wraps_i64_min_minus_one_to_i64_max() {
        let mut terms = TermTable::new();
        let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let t_min = int(&mut terms, i64::MIN);
        let t_one = int(&mut terms, 1);
        let t_sub = intern(&mut terms, TermOp::Sub, I64, vec![t_min, t_one]);
        let t_max = int(&mut terms, i64::MAX);
        let t_eq = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![t_sub, t_max]);

        let vc = VerificationConditions {
            spec: "wrap_min_minus_one".into(),
            terms,
            raws: vec![],
            assumptions: vec![],
            obligations: vec![post(t_true, t_eq)],
        };

        let query = encode(&vc, CFG).unwrap();
        assert_eq!(query.logic, "ALL");
        let solver = z3::Solver::new_for_logic("ALL").unwrap();
        solver
            .load_smtlib2(format!("(set-logic ALL)\n{}", query.body))
            .unwrap();
        assert_eq!(solver.check(), z3::SatResult::Unsat);
    }

    #[test]
    fn conflicting_raw_bindings_in_same_harness_return_error() {
        let mut terms = TermTable::new();
        let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let t_one = int(&mut terms, 1);
        let t_two = int(&mut terms, 2);
        let r0 = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![t_one]);
        let r1 = intern(&mut terms, TermOp::Raw(RawId(1)), Ty::Bool, vec![t_two]);

        let vc = VerificationConditions {
            spec: "conflict".into(),
            terms,
            raws: vec![raw("(= post_r 1)", "post_r"), raw("(= post_r 2)", "post_r")],
            assumptions: vec![],
            obligations: vec![post(t_true, r0), post(t_true, r1)],
        };

        let err = encode(&vc, CFG).unwrap_err();
        assert_eq!(
            err,
            EncodeError::ConflictingBinding {
                name: "post_r".into()
            }
        );
    }
}
