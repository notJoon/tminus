//! Fixed-width integer wrapping and algebraic bitwise encodings over SMT `Int`.

use std::collections::{HashMap, HashSet};

use num_bigint::{BigInt, Sign};
use tminus_ir::term::{self, Term, TermId, TermOp, Ty};

use crate::EncodeError;
use crate::encode::{TermEncoder, invalid_vc};

/// Memoization cache and usage tracking for direct `BitVec` term encoding.
#[derive(Default)]
pub(crate) struct BvCache {
    memo: HashMap<(TermId, u16), String>,
    used: HashSet<TermId>,
}

pub(crate) fn format_bigint(n: &BigInt) -> String {
    match n.sign() {
        Sign::Minus => format!("(- {})", n.magnitude()),
        _ => n.to_string(),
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

/// Converts a `(_ BitVec bits)` expression back into an SMT `Int` in the signed or unsigned range.
fn bv_to_int(bv: &str, bits: u16, signed: bool) -> Result<String, EncodeError> {
    let natural = format!("(bv2nat {bv})");
    if signed {
        return wrap_int(&natural, bits, true);
    }
    Ok(natural)
}

/// Resizes a bit-vector expression from `src_bits` to `dst_bits`.
fn resize_bv(expr: String, src_bits: u16, dst_bits: u16, signed: bool) -> String {
    match src_bits.cmp(&dst_bits) {
        std::cmp::Ordering::Equal => expr,
        std::cmp::Ordering::Less => {
            let ext = if signed { "sign_extend" } else { "zero_extend" };
            format!("((_ {ext} {}) {expr})", dst_bits - src_bits)
        }
        std::cmp::Ordering::Greater => format!("((_ extract {} 0) {expr})", dst_bits - 1),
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

    pub(crate) fn encode_bit_op(&mut self, id: TermId, term: &Term) -> Result<String, EncodeError> {
        let special = match term.op {
            TermOp::BitOr => self.shifted_digit_or(term)?,
            TermOp::BitAnd => self.constant_mask(term)?,
            TermOp::Shl | TermOp::Shr => self.constant_shift(term)?,
            _ => None,
        };
        if let Some(expr) = special {
            return Ok(expr);
        }
        let Ty::Int { bits, signed } = term.ty else {
            return invalid_vc!("bit operation requires integer");
        };
        let bv = self.encode_bv(id, bits)?;
        self.bv.used.insert(id);
        bv_to_int(&bv, bits, signed)
    }

    fn contains_bit_op(&self, id: TermId, depth: usize) -> bool {
        if self.bv.used.contains(&id) {
            return true;
        }
        if depth > 16 {
            return false;
        }
        let Ok(term) = self.term_at(id) else {
            return false;
        };
        match term.op {
            TermOp::Ite => {
                term.args.len() == 3
                    && (self.contains_bit_op(term.args[1], depth + 1)
                        || self.contains_bit_op(term.args[2], depth + 1))
            }
            TermOp::Convert => {
                term.args.len() == 1 && self.contains_bit_op(term.args[0], depth + 1)
            }
            _ => false,
        }
    }

    /// Encodes `Eq`, `Lt`, or `Le` directly in `BitVec` when comparing two
    /// same-width fixed-width integers and at least one side involves bitwise
    /// or shift operations, avoiding nested `int2bv(bv2nat(...))` round-trips.
    pub(crate) fn try_encode_bv_cmp(
        &mut self,
        op: &TermOp,
        args: &[TermId],
    ) -> Result<Option<String>, EncodeError> {
        let &[a, b] = args else {
            return Ok(None);
        };
        let Ty::Int { bits, signed } = self.term_at(a)?.ty else {
            return Ok(None);
        };
        if bits == 0 || self.term_at(b)?.ty != (Ty::Int { bits, signed }) {
            return Ok(None);
        }
        if !self.contains_bit_op(a, 0) && !self.contains_bit_op(b, 0) {
            return Ok(None);
        }
        let sym = match op {
            TermOp::Eq => "=",
            TermOp::Lt if signed => "bvslt",
            TermOp::Lt => "bvult",
            TermOp::Le if signed => "bvsle",
            TermOp::Le => "bvule",
            _ => return Ok(None),
        };
        let bv_a = self.encode_bv(a, bits)?;
        let bv_b = self.encode_bv(b, bits)?;
        Ok(Some(format!("({sym} {bv_a} {bv_b})")))
    }

    fn encode_bv_shift_count(
        &mut self,
        rhs: TermId,
        target_bits: u16,
    ) -> Result<String, EncodeError> {
        let (bits, signed) = match self.term_at(rhs)?.ty {
            Ty::Int { bits, signed } if bits > 0 => (bits, signed),
            _ => {
                let b = self.encoded(rhs);
                return Ok(format!(
                    "((_ int2bv {target_bits}) (ite (>= {b} {target_bits}) {target_bits} {b}))"
                ));
            }
        };
        let r = self.encode_bv(rhs, bits)?;
        let lim = format!("(_ bv{target_bits} {target_bits})");
        if bits <= target_bits {
            let count = resize_bv(r, bits, target_bits, signed);
            return Ok(format!("(ite (bvuge {count} {lim}) {lim} {count})"));
        }
        let lim_wide = format!("(_ bv{target_bits} {bits})");
        let low = resize_bv(r.clone(), bits, target_bits, false);
        Ok(format!("(ite (bvuge {r} {lim_wide}) {lim} {low})"))
    }

    /// Encodes a fixed-width integer term directly as a `(_ BitVec bits)` term,
    /// staying inside bit-vectors across bitwise/shift/branch/arithmetic nodes
    /// and converting via `int2bv` only at non-BV leaves.
    pub(crate) fn encode_bv(&mut self, id: TermId, bits: u16) -> Result<String, EncodeError> {
        if let Some(cached) = self.bv.memo.get(&(id, bits)) {
            return Ok(cached.clone());
        }
        let term = self.term_at(id)?;
        let same_width = matches!(term.ty, Ty::Int { bits: w, .. } if w == bits);
        let expr = match &term.op {
            TermOp::Int(n) => {
                let (modulus, _) = int_range(bits)?;
                let mut v = n % &modulus;
                if v.sign() == Sign::Minus {
                    v += &modulus;
                }
                format!("(_ bv{v} {bits})")
            }
            TermOp::BitNot if same_width => {
                let [a] = self.fixed_ids(&term.args)?;
                let a = self.encode_bv(a, bits)?;
                format!("(bvnot {a})")
            }
            TermOp::BitAnd | TermOp::BitOr | TermOp::BitXor | TermOp::BitAndNot if same_width => {
                let [a, b] = self.fixed_ids(&term.args)?;
                let a = self.encode_bv(a, bits)?;
                let b = self.encode_bv(b, bits)?;
                match term.op {
                    TermOp::BitAnd => format!("(bvand {a} {b})"),
                    TermOp::BitOr => format!("(bvor {a} {b})"),
                    TermOp::BitXor => format!("(bvxor {a} {b})"),
                    TermOp::BitAndNot => format!("(bvand {a} (bvnot {b}))"),
                    _ => unreachable!(),
                }
            }
            TermOp::Shl | TermOp::Shr if same_width => {
                let Ty::Int { signed, .. } = term.ty else {
                    unreachable!()
                };
                let [a, b] = self.fixed_ids(&term.args)?;
                let a = self.encode_bv(a, bits)?;
                let b = self.encode_bv_shift_count(b, bits)?;
                let sym = match term.op {
                    TermOp::Shl => "bvshl",
                    TermOp::Shr if signed => "bvashr",
                    TermOp::Shr => "bvlshr",
                    _ => unreachable!(),
                };
                format!("({sym} {a} {b})")
            }
            TermOp::Ite if same_width => {
                let [c, t, e] = self.fixed_ids(&term.args)?;
                let c = self.encoded(c).to_owned();
                let t = self.encode_bv(t, bits)?;
                let e = self.encode_bv(e, bits)?;
                format!("(ite {c} {t} {e})")
            }
            TermOp::Neg if same_width => {
                let [a] = self.fixed_ids(&term.args)?;
                let a = self.encode_bv(a, bits)?;
                format!("(bvneg {a})")
            }
            TermOp::Add | TermOp::Sub | TermOp::Mul if same_width => {
                let [a, b] = self.fixed_ids(&term.args)?;
                let a = self.encode_bv(a, bits)?;
                let b = self.encode_bv(b, bits)?;
                let sym = match term.op {
                    TermOp::Add => "bvadd",
                    TermOp::Sub => "bvsub",
                    TermOp::Mul => "bvmul",
                    _ => unreachable!(),
                };
                format!("({sym} {a} {b})")
            }
            TermOp::Convert if same_width => {
                let [arg] = self.fixed_ids(&term.args)?;
                match self.term_at(arg)?.ty {
                    Ty::Int {
                        bits: src_bits,
                        signed: src_signed,
                    } if src_bits > 0 => {
                        let a = self.encode_bv(arg, src_bits)?;
                        resize_bv(a, src_bits, bits, src_signed)
                    }
                    _ => format!("((_ int2bv {bits}) {})", self.encoded(id)),
                }
            }
            _ => format!("((_ int2bv {bits}) {})", self.encoded(id)),
        };

        let result = if !term.args.is_empty()
            && !matches!(term.op, TermOp::Int(_))
            && self.cache.is_shared(id)
        {
            let name = self.names.fresh(format!("$bv_{}_{bits}", id.0));
            self.decls
                .define_fun(&name, &format!("(_ BitVec {bits})"), &expr);
            name
        } else {
            expr
        };
        self.bv.memo.insert((id, bits), result.clone());
        Ok(result)
    }

    /// Rewrites disjoint `|` (e.g. `(h << k) | (l >> (w - k))` or range-guarded `(h << k) | (x - base)`) as `+`.
    fn shifted_digit_or(&self, term: &Term) -> Result<Option<String>, EncodeError> {
        let &[a, b] = term.args.as_slice() else {
            return Ok(None);
        };
        let Ty::Int { bits, signed } = term.ty else {
            return Ok(None);
        };
        for (hi, lo) in [(a, b), (b, a)] {
            let (shift, low) = (self.term_at(hi)?, self.term_at(lo)?);
            if shift.op != TermOp::Shl || shift.ty != term.ty || low.ty != term.ty {
                continue;
            }
            let &[_, k] = shift.args.as_slice() else {
                continue;
            };
            let Some(k) = self.shift_count(k, bits).filter(|k| (1..bits).contains(k)) else {
                continue;
            };
            match low.op {
                TermOp::Shr if !signed => {
                    let &[_, r] = low.args.as_slice() else {
                        continue;
                    };
                    if self.shift_count(r, bits).is_some_and(|r| r >= bits - k) {
                        return Ok(Some(format!(
                            "(+ {} {})",
                            self.encoded(hi),
                            self.encoded(lo)
                        )));
                    }
                }
                TermOp::Sub => {
                    let &[x, base] = low.args.as_slice() else {
                        continue;
                    };
                    let Some(base) = self.int_lit(base) else {
                        continue;
                    };
                    let limit = format_bigint(&(&base + (BigInt::from(1u8) << k)));
                    let base = format_bigint(&base);
                    let (hi, x) = (self.encoded(hi), self.encoded(x));
                    let fallback = bv_to_int(
                        &format!("(bvor ((_ int2bv {bits}) hi) ((_ int2bv {bits}) lo))"),
                        bits,
                        signed,
                    )?;
                    return Ok(Some(format!(
                        "(let ((hi {hi}) (x {x})) (let ((lo (- x {base}))) (ite (and (<= {base} x) (< x {limit})) (+ hi lo) {fallback})))"
                    )));
                }
                _ => {}
            }
        }
        Ok(None)
    }

    /// Rewrites `x & (2^k - 1)` into `(mod x 2^k)` without `int2bv`.
    fn constant_mask(&self, term: &Term) -> Result<Option<String>, EncodeError> {
        let &[lhs, rhs] = term.args.as_slice() else {
            return Ok(None);
        };
        let Ty::Int { bits, signed } = term.ty else {
            return Ok(None);
        };
        let (modulus, _) = int_range(bits)?;
        for (mask, value) in [(rhs, lhs), (lhs, rhs)] {
            let Some(mask) = self.int_lit(mask) else {
                continue;
            };
            let mask = mask & (&modulus - 1u8);
            let period = &mask + 1u8;
            if (&mask & &period) != BigInt::ZERO {
                continue;
            }
            let value = self.encoded(value);
            if signed && period == modulus {
                return wrap_int(value, bits, true).map(Some);
            }
            return Ok(Some(format!("(mod {value} {period})")));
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
            || (depth > 0 && self.cache.is_shared(root))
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
        let &[lhs, rhs] = term.args.as_slice() else {
            return Ok(None);
        };
        let Ty::Int { bits, signed } = term.ty else {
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
        if shift == 0 {
            return wrap_int(value, bits, signed).map(Some);
        }
        if shift == bits && (term.op == TermOp::Shl || !signed) {
            return Ok(Some(format!("(mod {value} 1)")));
        }
        let factor = BigInt::from(1u8) << shift;
        let expr = match term.op {
            TermOp::Shl => wrap_int(&format!("(* {value} {factor})"), bits, signed)?,
            _ => format!("(div {} {factor})", wrap_int(value, bits, signed)?),
        };
        Ok(Some(expr))
    }
}
