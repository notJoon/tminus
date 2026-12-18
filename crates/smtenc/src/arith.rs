//! Fixed-width integer wrapping and algebraic bitwise encodings over SMT `Int`.

use num_bigint::{BigInt, Sign};
use tminus_ir::term::{self, Term, TermId, TermOp, Ty};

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
        self.used_bv.insert(id);
        let natural = format!("(bv2nat {bv})");
        if signed {
            wrap_int(&natural, bits, true)
        } else {
            Ok(natural)
        }
    }

    fn contains_bit_op(&self, id: TermId, depth: usize) -> bool {
        if self.used_bv.contains(&id) {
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
        if args.len() != 2 {
            return Ok(None);
        }
        let (a, b) = (args[0], args[1]);
        let (ty_a, ty_b) = (self.term_at(a)?.ty.clone(), self.term_at(b)?.ty.clone());
        let (
            Ty::Int {
                bits: bits_a,
                signed: signed_a,
            },
            Ty::Int {
                bits: bits_b,
                signed: signed_b,
            },
        ) = (ty_a, ty_b)
        else {
            return Ok(None);
        };
        if bits_a != bits_b || bits_a == 0 || signed_a != signed_b {
            return Ok(None);
        }
        if !self.contains_bit_op(a, 0) && !self.contains_bit_op(b, 0) {
            return Ok(None);
        }
        let bv_a = self.encode_bv(a, bits_a)?;
        let bv_b = self.encode_bv(b, bits_a)?;
        let sym = match op {
            TermOp::Eq => "=",
            TermOp::Lt if signed_a => "bvslt",
            TermOp::Lt => "bvult",
            TermOp::Le if signed_a => "bvsle",
            TermOp::Le => "bvule",
            _ => return Ok(None),
        };
        Ok(Some(format!("({sym} {bv_a} {bv_b})")))
    }

    fn encode_bv_shift_count(
        &mut self,
        rhs: TermId,
        target_bits: u16,
    ) -> Result<String, EncodeError> {
        let rhs_ty = self.term_at(rhs)?.ty.clone();
        match rhs_ty {
            Ty::Int { bits, signed } if bits > 0 => {
                let r = self.encode_bv(rhs, bits)?;
                if bits == target_bits {
                    let lim = format!("(_ bv{target_bits} {target_bits})");
                    Ok(format!("(ite (bvuge {r} {lim}) {lim} {r})"))
                } else if bits < target_bits {
                    let ext = if signed { "sign_extend" } else { "zero_extend" };
                    let widened = format!("((_ {ext} {}) {r})", target_bits - bits);
                    let lim = format!("(_ bv{target_bits} {target_bits})");
                    Ok(format!("(ite (bvuge {widened} {lim}) {lim} {widened})"))
                } else {
                    let lim_wide = format!("(_ bv{target_bits} {bits})");
                    let lim_narrow = format!("(_ bv{target_bits} {target_bits})");
                    let low = format!("((_ extract {} 0) {r})", target_bits - 1);
                    Ok(format!("(ite (bvuge {r} {lim_wide}) {lim_narrow} {low})"))
                }
            }
            _ => {
                let b = self.encoded(rhs).to_owned();
                Ok(format!(
                    "((_ int2bv {target_bits}) (ite (>= {b} {target_bits}) {target_bits} {b}))"
                ))
            }
        }
    }

    /// Encodes a fixed-width integer term directly as a `(_ BitVec bits)` term,
    /// staying inside bit-vectors across bitwise/shift/branch/arithmetic nodes
    /// and converting via `int2bv` only at non-BV leaves.
    pub(crate) fn encode_bv(&mut self, id: TermId, bits: u16) -> Result<String, EncodeError> {
        if let Some(cached) = self.bv_memo.get(&(id, bits)) {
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
                let a = self.encode_bv(term.args[0], bits)?;
                format!("(bvnot {a})")
            }
            TermOp::BitAnd | TermOp::BitOr | TermOp::BitXor | TermOp::BitAndNot if same_width => {
                let a = self.encode_bv(term.args[0], bits)?;
                let b = self.encode_bv(term.args[1], bits)?;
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
                let a = self.encode_bv(term.args[0], bits)?;
                let b = self.encode_bv_shift_count(term.args[1], bits)?;
                let sym = match term.op {
                    TermOp::Shl => "bvshl",
                    TermOp::Shr if signed => "bvashr",
                    TermOp::Shr => "bvlshr",
                    _ => unreachable!(),
                };
                format!("({sym} {a} {b})")
            }
            TermOp::Ite if same_width && term.args.len() == 3 => {
                let c = self.encoded(term.args[0]).to_owned();
                let t = self.encode_bv(term.args[1], bits)?;
                let e = self.encode_bv(term.args[2], bits)?;
                format!("(ite {c} {t} {e})")
            }
            TermOp::Neg if same_width => {
                let a = self.encode_bv(term.args[0], bits)?;
                format!("(bvneg {a})")
            }
            TermOp::Add | TermOp::Sub | TermOp::Mul if same_width => {
                let a = self.encode_bv(term.args[0], bits)?;
                let b = self.encode_bv(term.args[1], bits)?;
                let sym = match term.op {
                    TermOp::Add => "bvadd",
                    TermOp::Sub => "bvsub",
                    TermOp::Mul => "bvmul",
                    _ => unreachable!(),
                };
                format!("({sym} {a} {b})")
            }
            TermOp::Convert if same_width && term.args.len() == 1 => {
                let arg = term.args[0];
                match self.term_at(arg)?.ty {
                    Ty::Int {
                        bits: src_bits,
                        signed: src_signed,
                    } if src_bits > 0 => {
                        let a = self.encode_bv(arg, src_bits)?;
                        if src_bits == bits {
                            a
                        } else if src_bits < bits {
                            let ext = if src_signed {
                                "sign_extend"
                            } else {
                                "zero_extend"
                            };
                            format!("((_ {ext} {}) {a})", bits - src_bits)
                        } else {
                            format!("((_ extract {} 0) {a})", bits - 1)
                        }
                    }
                    _ => format!("((_ int2bv {bits}) {})", self.encoded(id)),
                }
            }
            _ => format!("((_ int2bv {bits}) {})", self.encoded(id)),
        };

        let result = if !term.args.is_empty()
            && !matches!(term.op, TermOp::Int(_))
            && self.use_count(id) > 1
        {
            let name = self.names.fresh(format!("$bv_{}_{bits}", id.0));
            self.binding_defs
                .push(format!("(define-fun {name} () (_ BitVec {bits}) {expr})"));
            name
        } else {
            expr
        };
        self.bv_memo.insert((id, bits), result.clone());
        Ok(result)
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
