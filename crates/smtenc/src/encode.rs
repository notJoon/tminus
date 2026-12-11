//! Encoding of verification conditions into SMT-LIB2 text.

use std::collections::HashMap;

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

    let mut assumption_asserts = Vec::with_capacity(vc.assumptions.len());
    let mut assumption_ids = Vec::with_capacity(vc.assumptions.len());
    for (idx, a) in vc.assumptions.iter().enumerate() {
        let expr = state.encode_term(a.term)?;
        assumption_asserts.push(format!("(assert {expr})"));
        assumption_ids.push(AssumptionId(idx as u32));
    }

    let mut ob_exprs = Vec::with_capacity(vc.obligations.len());
    let mut obligation_ids = Vec::with_capacity(vc.obligations.len());
    for (idx, ob) in vc.obligations.iter().enumerate() {
        let pred = state.encode_term(ob.predicate)?;
        let expr = if state.is_bool_true(ob.guard)? {
            pred
        } else {
            let guard = state.encode_term(ob.guard)?;
            format!("(=> {guard} {pred})")
        };
        ob_exprs.push(expr);
        obligation_ids.push(ObligationId(idx as u32));
    }

    let goal = match ob_exprs.as_slice() {
        [] => "true".to_owned(),
        [only] => only.clone(),
        many => format!("(and {})", many.join(" ")),
    };

    let mut lines = state.enc.decls;
    lines.extend(assumption_asserts);
    lines.push(format!("(assert (not {goal}))"));
    let mut body = lines.join("\n");
    body.push('\n');

    let raws = (0..vc.raws.len()).map(|i| RawId(i as u32)).collect();
    Ok(SmtQuery {
        spec: vc.spec.clone(),
        logic: "ALL".into(),
        body,
        obligations: obligation_ids,
        assumptions: assumption_ids,
        raws,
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

    fn is_bool_true(&self, id: TermId) -> Result<bool, EncodeError> {
        Ok(matches!(self.term_at(id)?.op, TermOp::Bool(true)))
    }

    fn encode_term(&mut self, id: TermId) -> Result<String, EncodeError> {
        if let Some(cached) = self.enc.memo.get(&(id, Repr::Natural)) {
            return Ok(cached.clone());
        }

        let term = self.term_at(id)?;
        let expr = match &term.op {
            TermOp::Int(n) => encode_int_literal(n, &term.ty)?,
            TermOp::Bool(b) => if *b { "true" } else { "false" }.to_owned(),

            TermOp::Not => {
                let [a] = self.encode_fixed::<1>(&term.args)?;
                format!("(not {a})")
            }
            TermOp::And => {
                let args = self.encode_many(&term.args)?;
                match args.as_slice() {
                    [] => "true".to_owned(),
                    [only] => only.clone(),
                    many => format!("(and {})", many.join(" ")),
                }
            }
            TermOp::Or => {
                let args = self.encode_many(&term.args)?;
                match args.as_slice() {
                    [] => "false".to_owned(),
                    [only] => only.clone(),
                    many => format!("(or {})", many.join(" ")),
                }
            }
            TermOp::Implies => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                format!("(=> {a} {b})")
            }
            TermOp::Ite => {
                let [c, t, e] = self.encode_fixed::<3>(&term.args)?;
                format!("(ite {c} {t} {e})")
            }
            TermOp::Eq => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                format!("(= {a} {b})")
            }
            TermOp::Lt => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                format!("(< {a} {b})")
            }
            TermOp::Le => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                format!("(<= {a} {b})")
            }

            TermOp::Add => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                wrap_for_type(&format!("(+ {a} {b})"), &term.ty)?
            }
            TermOp::Sub => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                wrap_for_type(&format!("(- {a} {b})"), &term.ty)?
            }
            TermOp::Mul => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                wrap_for_type(&format!("(* {a} {b})"), &term.ty)?
            }
            TermOp::Neg => {
                let [a] = self.encode_fixed::<1>(&term.args)?;
                wrap_for_type(&format!("(- {a})"), &term.ty)?
            }

            TermOp::Raw(raw_id) => self.encode_raw(*raw_id, &term.args)?,

            other => return Err(EncodeError::Unsupported(format!("term op {other:?}"))),
        };

        self.enc.memo.insert((id, Repr::Natural), expr.clone());
        Ok(expr)
    }

    fn encode_many(&mut self, args: &[TermId]) -> Result<Vec<String>, EncodeError> {
        let mut out = Vec::with_capacity(args.len());
        for &arg in args {
            out.push(self.encode_term(arg)?);
        }
        Ok(out)
    }

    fn encode_fixed<const N: usize>(
        &mut self,
        args: &[TermId],
    ) -> Result<[String; N], EncodeError> {
        if args.len() != N {
            return Err(EncodeError::InvalidVc(format!(
                "expected {N} term arguments, got {}",
                args.len()
            )));
        }
        let vec = self.encode_many(args)?;
        vec.try_into()
            .map_err(|_| EncodeError::InvalidVc("arity conversion failed".into()))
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

fn smt_sort(ty: &Ty) -> Result<&'static str, EncodeError> {
    match ty {
        Ty::Bool => Ok("Bool"),
        Ty::Int { .. } | Ty::MathInt => Ok("Int"),
        other => Err(EncodeError::Unsupported(format!("SMT sort for {other:?}"))),
    }
}

fn format_bigint(n: &BigInt) -> String {
    if n.sign() == Sign::Minus {
        format!("(- {})", -n)
    } else {
        n.to_string()
    }
}

fn encode_int_literal(n: &BigInt, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(format_bigint(n)),
        Ty::Int { bits, signed } => {
            if *bits == 0 {
                return Err(EncodeError::InvalidVc("zero-width integer type".into()));
            }
            let modulus = BigInt::from(1u8) << usize::from(*bits);
            if *signed {
                let half = BigInt::from(1u8) << usize::from(*bits - 1);
                if *n >= -&half && *n < half {
                    Ok(format_bigint(n))
                } else {
                    wrap_int(&format_bigint(n), *bits, true)
                }
            } else if *n >= BigInt::ZERO && *n < modulus {
                Ok(format_bigint(n))
            } else {
                wrap_int(&format_bigint(n), *bits, false)
            }
        }
        other => Err(EncodeError::InvalidVc(format!(
            "int literal has non-int type {other:?}"
        ))),
    }
}

fn wrap_for_type(expr: &str, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(expr.to_owned()),
        Ty::Int { bits, signed } => wrap_int(expr, *bits, *signed),
        other => Err(EncodeError::InvalidVc(format!(
            "arithmetic result has non-int type {other:?}"
        ))),
    }
}

fn wrap_int(expr: &str, bits: u16, signed: bool) -> Result<String, EncodeError> {
    if bits == 0 {
        return Err(EncodeError::InvalidVc("zero-width integer type".into()));
    }
    let modulus = BigInt::from(1u8) << usize::from(bits);
    if signed {
        let half = BigInt::from(1u8) << usize::from(bits - 1);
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
    use vcgen::term::{Term, TermId, TermOp, TermTable, Ty};
    use vcgen::{Obligation, ObligationKind, Origin, RawId, RawSmt, VerificationConditions};

    use super::*;

    fn dummy_origin() -> Origin {
        Origin {
            func: FuncId(0),
            stmt: StmtId(0),
            span: None,
            spec: None,
        }
    }

    fn intern(terms: &mut TermTable, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
        let (idx, _) = terms.insert_full(Term { op, ty, args });
        TermId(idx as u32)
    }

    #[test]
    fn signed_64_bit_sub_wraps_i64_min_minus_one_to_i64_max() {
        let mut terms = TermTable::new();
        let i64_ty = Ty::Int {
            bits: 64,
            signed: true,
        };
        let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let t_min = intern(
            &mut terms,
            TermOp::Int(BigInt::from(i64::MIN)),
            i64_ty.clone(),
            vec![],
        );
        let t_one = intern(
            &mut terms,
            TermOp::Int(BigInt::from(1)),
            i64_ty.clone(),
            vec![],
        );
        let t_sub = intern(&mut terms, TermOp::Sub, i64_ty.clone(), vec![t_min, t_one]);
        let t_max = intern(
            &mut terms,
            TermOp::Int(BigInt::from(i64::MAX)),
            i64_ty,
            vec![],
        );
        let t_eq = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![t_sub, t_max]);

        let vc = VerificationConditions {
            spec: "wrap_min_minus_one".into(),
            terms,
            raws: vec![],
            assumptions: vec![],
            obligations: vec![Obligation {
                kind: ObligationKind::Postcondition,
                guard: t_true,
                predicate: t_eq,
                origin: dummy_origin(),
            }],
        };

        let query = encode(&vc, EncoderConfig { use_bounds: false }).unwrap();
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
        let i64_ty = Ty::Int {
            bits: 64,
            signed: true,
        };
        let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let t_one = intern(
            &mut terms,
            TermOp::Int(BigInt::from(1)),
            i64_ty.clone(),
            vec![],
        );
        let t_two = intern(&mut terms, TermOp::Int(BigInt::from(2)), i64_ty, vec![]);
        let r0 = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![t_one]);
        let r1 = intern(&mut terms, TermOp::Raw(RawId(1)), Ty::Bool, vec![t_two]);

        let vc = VerificationConditions {
            spec: "conflict".into(),
            terms,
            raws: vec![
                RawSmt {
                    text: "(= post_r 1)".into(),
                    binds: vec!["post_r".into()],
                    origin: dummy_origin(),
                },
                RawSmt {
                    text: "(= post_r 2)".into(),
                    binds: vec!["post_r".into()],
                    origin: dummy_origin(),
                },
            ],
            assumptions: vec![],
            obligations: vec![
                Obligation {
                    kind: ObligationKind::Postcondition,
                    guard: t_true,
                    predicate: r0,
                    origin: dummy_origin(),
                },
                Obligation {
                    kind: ObligationKind::Postcondition,
                    guard: t_true,
                    predicate: r1,
                    origin: dummy_origin(),
                },
            ],
        };

        let err = encode(&vc, EncoderConfig { use_bounds: false }).unwrap_err();
        assert_eq!(
            err,
            EncodeError::ConflictingBinding {
                name: "post_r".into()
            }
        );
    }
}
