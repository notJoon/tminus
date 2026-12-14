//! Fixed-width integer wrapping and algebraic bitwise encodings over SMT `Int`.

use num_bigint::{BigInt, Sign};
use vcgen::term::{self, Term, TermId, TermOp, Ty};

use crate::EncodeError;
use crate::encode::{TermEncoder, invalid_vc};

pub(crate) fn format_bigint(n: &BigInt) -> String {
    if n.sign() == Sign::Minus {
        format!("(- {})", n.magnitude())
    } else {
        n.to_string()
    }
}

pub(crate) fn int_range(bits: u16) -> Result<(BigInt, BigInt), EncodeError> {
    term::int_range(bits).ok_or_else(|| EncodeError::InvalidVc("zero-width integer type".into()))
}

fn eval_int(n: &BigInt, ty: &Ty) -> Result<BigInt, EncodeError> {
    match ty {
        Ty::MathInt => Ok(n.clone()),
        Ty::Int { bits, signed } => {
            let (modulus, half) = int_range(*bits)?;
            let v = n & (&modulus - 1u8);
            Ok(if *signed && v >= half { v - modulus } else { v })
        }
        other => invalid_vc!("int literal has non-int type {other:?}"),
    }
}

pub(crate) fn encode_int_literal(n: &BigInt, ty: &Ty) -> Result<String, EncodeError> {
    eval_int(n, ty).map(|v| format_bigint(&v))
}

pub(crate) fn wrap_for_type(expr: String, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(expr),
        Ty::Int { bits, signed } => wrap_int(&expr, *bits, *signed),
        other => invalid_vc!("arithmetic result has non-int type {other:?}"),
    }
}

/// Wraps `expr` into the unsigned `[0, 2^bits)` or two's-complement `[-2^(bits-1), 2^(bits-1))` range.
pub(crate) fn wrap_int(expr: &str, bits: u16, signed: bool) -> Result<String, EncodeError> {
    let (modulus, half) = int_range(bits)?;
    Ok(if signed {
        format!("(- (mod (+ {expr} {half}) {modulus}) {half})")
    } else {
        format!("(mod {expr} {modulus})")
    })
}

/// Fallback bit-vector round-trip (`int2bv` -> op -> `bv2nat`) when no algebraic `Int` rule applies.
fn word_bit_op(
    op: &TermOp,
    a: &str,
    b: &str,
    bits: u16,
    signed: bool,
) -> Result<String, EncodeError> {
    let name = match op {
        TermOp::BitAnd | TermOp::BitAndNot => "bvand",
        TermOp::BitOr => "bvor",
        TermOp::BitXor => "bvxor",
        TermOp::Shl => "bvshl",
        _ if signed => "bvashr",
        _ => "bvlshr",
    };
    let count = if matches!(op, TermOp::Shl | TermOp::Shr) {
        format!("(ite (>= {b} {bits}) {bits} {b})")
    } else {
        b.to_owned()
    };
    let rhs = if *op == TermOp::BitAndNot {
        format!("(bvnot ((_ int2bv {bits}) {count}))")
    } else {
        format!("((_ int2bv {bits}) {count})")
    };
    let natural = format!("(bv2nat ({name} ((_ int2bv {bits}) {a}) {rhs}))");
    if signed {
        wrap_int(&natural, bits, true)
    } else {
        Ok(natural)
    }
}

impl TermEncoder<'_> {
    fn int_lit(&self, id: TermId) -> Option<BigInt> {
        let term = self.term_at(id).ok()?;
        let TermOp::Int(n) = &term.op else {
            return None;
        };
        eval_int(n, &term.ty).ok()
    }

    fn shift_count(&self, id: TermId, bits: u16) -> Option<u16> {
        let count = self.int_lit(id)?;
        (count.sign() != Sign::Minus).then(|| u16::try_from(&count).unwrap_or(u16::MAX).min(bits))
    }

    pub(crate) fn encode_quo(&self, term: &Term) -> Result<String, EncodeError> {
        let [a, b] = self.fixed(&term.args)?;
        let trunc = if matches!(term.ty, Ty::Int { signed: false, .. }) {
            format!("(div {a} {b})")
        } else {
            format!(
                "(let ((a {a}) (b {b})) (ite (= (< a 0) (< b 0)) (div (abs a) (abs b)) (- (div (abs a) (abs b)))))"
            )
        };
        wrap_for_type(trunc, &term.ty)
    }

    pub(crate) fn encode_rem(&self, term: &Term) -> Result<String, EncodeError> {
        let [a, b] = self.fixed(&term.args)?;
        Ok(if matches!(term.ty, Ty::Int { signed: true, .. }) {
            format!(
                "(let ((a {a}) (b {b})) (let ((r (mod (abs a) (abs b)))) (ite (< a 0) (- r) r)))"
            )
        } else {
            format!("(mod {a} {b})")
        })
    }

    pub(crate) fn encode_bit_not(&self, term: &Term) -> Result<String, EncodeError> {
        let [v] = self.fixed(&term.args)?;
        let Ty::Int { bits, signed } = term.ty else {
            return invalid_vc!("complement requires integer");
        };
        let mask = if signed {
            BigInt::from(-1)
        } else {
            int_range(bits)?.0 - 1u8
        };
        Ok(format!("(- {} {v})", format_bigint(&mask)))
    }

    pub(crate) fn encode_bit_op(&self, term: &Term) -> Result<String, EncodeError> {
        let special = match term.op {
            TermOp::BitOr => self.shifted_digit_or(term)?,
            TermOp::BitAnd => self.constant_mask(term)?,
            TermOp::Shl | TermOp::Shr => self.constant_shift(term)?,
            _ => None,
        };
        if let Some(expr) = special {
            return Ok(expr);
        }
        let [a, b] = self.fixed(&term.args)?;
        let Ty::Int { bits, signed } = term.ty else {
            return invalid_vc!("bit operation requires integer");
        };
        word_bit_op(&term.op, a, b, bits, signed)
    }

    /// Rewrites disjoint `|` (e.g. `(h << k) | (l >> (w - k))` or range-guarded `(h << k) | (x - base)`) as `+`.
    fn shifted_digit_or(&self, term: &Term) -> Result<Option<String>, EncodeError> {
        let (&[a, b], &Ty::Int { bits, signed }) = (term.args.as_slice(), &term.ty) else {
            return Ok(None);
        };
        for (hi, lo) in [(a, b), (b, a)] {
            let (shift, low) = (self.term_at(hi)?, self.term_at(lo)?);
            let (TermOp::Shl, &[_, k]) = (&shift.op, shift.args.as_slice()) else {
                continue;
            };
            if shift.ty != term.ty || low.ty != term.ty {
                continue;
            }
            let Some(k) = self.shift_count(k, bits).filter(|k| (1..bits).contains(k)) else {
                continue;
            };
            if !signed
                && let (TermOp::Shr, &[_, r]) = (&low.op, low.args.as_slice())
                && self.shift_count(r, bits).is_some_and(|r| r >= bits - k)
            {
                return Ok(Some(format!(
                    "(+ {} {})",
                    self.encoded(hi),
                    self.encoded(lo)
                )));
            }
            if let (TermOp::Sub, &[x, base]) = (&low.op, low.args.as_slice())
                && let Some(base) = self.int_lit(base)
            {
                let limit = format_bigint(&(&base + (BigInt::from(1u8) << k)));
                let base = format_bigint(&base);
                let (hi, x) = (self.encoded(hi), self.encoded(x));
                let fallback = word_bit_op(&TermOp::BitOr, "hi", "lo", bits, signed)?;
                return Ok(Some(format!(
                    "(let ((hi {hi}) (x {x})) (let ((lo (- x {base}))) (ite (and (<= {base} x) (< x {limit})) (+ hi lo) {fallback})))"
                )));
            }
        }
        Ok(None)
    }

    /// Rewrites `x & (2^k - 1)` into `(mod x 2^k)` without `int2bv`.
    fn constant_mask(&self, term: &Term) -> Result<Option<String>, EncodeError> {
        let (&[lhs, rhs], &Ty::Int { bits, signed }) = (term.args.as_slice(), &term.ty) else {
            return Ok(None);
        };
        for (mask, value) in [(rhs, lhs), (lhs, rhs)] {
            let Some(literal) = self.int_lit(mask) else {
                continue;
            };
            let (modulus, _) = int_range(bits)?;
            let mask = &literal & (&modulus - 1u8);
            let period = &mask + 1u8;
            if (&mask & &period) != BigInt::ZERO {
                continue;
            }
            let value = self.encoded(value);
            return Ok(Some(if signed && period == modulus {
                wrap_int(value, bits, true)?
            } else {
                format!("(mod {value} {period})")
            }));
        }
        Ok(None)
    }

    /// Projects the high bit through single-use same-width bitwise operators.
    fn high_bit(
        &self,
        root: TermId,
        bits: u16,
        half: &BigInt,
        depth: usize,
    ) -> Result<Option<String>, EncodeError> {
        let term = self.term_at(root)?;
        if depth >= 64
            || !matches!(term.ty, Ty::Int { bits: w, .. } if w == bits)
            || (depth > 0 && self.use_count(root) > 1)
        {
            return Ok(None);
        }
        let sub = |a| -> Result<String, EncodeError> {
            Ok(match self.high_bit(a, bits, half, depth + 1)? {
                Some(s) => s,
                None => format!("(>= {} {half})", wrap_int(self.encoded(a), bits, false)?),
            })
        };
        Ok(Some(match (&term.op, term.args.as_slice()) {
            (TermOp::BitNot, &[a]) => format!("(not {})", sub(a)?),
            (TermOp::BitAnd, &[a, b]) => format!("(and {} {})", sub(a)?, sub(b)?),
            (TermOp::BitOr, &[a, b]) => format!("(or {} {})", sub(a)?, sub(b)?),
            (TermOp::BitXor, &[a, b]) => format!("(xor {} {})", sub(a)?, sub(b)?),
            (TermOp::BitAndNot, &[a, b]) => format!("(not (=> {} {}))", sub(a)?, sub(b)?),
            _ => return Ok(None),
        }))
    }

    /// Rewrites constant-count shifts into `* 2^k` / `div 2^k` (or `high_bit` projection for `x >> (w - 1)`).
    fn constant_shift(&self, term: &Term) -> Result<Option<String>, EncodeError> {
        let (&[lhs, rhs], &Ty::Int { bits, signed }) = (term.args.as_slice(), &term.ty) else {
            return Ok(None);
        };
        let Some(shift) = self.shift_count(rhs, bits) else {
            return Ok(None);
        };
        if term.op == TermOp::Shr && bits > 1 && shift == bits - 1 {
            let (_, half) = int_range(bits)?;
            if let Some(high) = self.high_bit(lhs, bits, &half, 0)? {
                let set = if signed { "(- 1)" } else { "1" };
                return Ok(Some(format!("(ite {high} {set} 0)")));
            }
        }
        let value = self.encoded(lhs);
        Ok(Some(if shift == 0 {
            wrap_int(value, bits, signed)?
        } else if shift == bits && (term.op == TermOp::Shl || !signed) {
            format!("(mod {value} 1)")
        } else {
            let factor = BigInt::from(1u8) << shift;
            if term.op == TermOp::Shl {
                wrap_int(&format!("(* {value} {factor})"), bits, signed)?
            } else {
                format!("(div {} {factor})", wrap_int(value, bits, signed)?)
            }
        }))
    }
}
