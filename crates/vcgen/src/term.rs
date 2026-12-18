//! Immutable term DAG and folding builder. A term's index in the table is its TermId.

use indexmap::IndexSet;
use num_bigint::BigInt;

use crate::ir::Op;
use crate::{RawId, VcError};

id!(TermId);

pub(crate) const TRUE: TermId = TermId(0);
pub(crate) const FALSE: TermId = TermId(1);

/// Append only during one query, so `insert_full` indexes are stable TermIds.
pub type TermTable = IndexSet<Term>;

/// Returns the TermId of `Term { op, ty, args }`, adding it if new.
pub fn intern(terms: &mut TermTable, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
    let (idx, _) = terms.insert_full(Term { op, ty, args });
    TermId(idx as u32)
}

/// Modulus 2^bits and half range 2^(bits-1) of an integer width, or None for width 0.
pub fn int_range(bits: u16) -> Option<(BigInt, BigInt)> {
    let bits = usize::from(bits.checked_sub(1)?);
    let half = BigInt::from(1u8) << bits;
    Some((&half << 1u8, half))
}

/// Equality key is op, type and children. Origins live on obligations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Term {
    pub op: TermOp,
    pub ty: Ty,
    pub args: Vec<TermId>,
}

// Hash these fields in Term's declaration order so a borrowed key finds the owned term.
impl indexmap::Equivalent<Term> for (&TermOp, &Ty, &[TermId]) {
    fn equivalent(&self, term: &Term) -> bool {
        self.0 == &term.op && self.1 == &term.ty && self.2 == term.args
    }
}

/// Symbolic term types lowered to SMT `Int`, `Bool`, `Array`, or uninterpreted sorts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Str,
    Bool,
    /// Arithmetic on this type wraps at `bits`.
    Int {
        bits: u16,
        signed: bool,
    },
    /// Unbounded integer, e.g. spec values such as v256.
    MathInt,
    Array {
        index: Box<Ty>,
        elem: Box<Ty>,
    },
    /// Uninterpreted sort such as Bytes32.
    Sort(String),
}

pub(crate) const GO_INT: Ty = Ty::Int {
    bits: 64,
    signed: true,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TermOp {
    Int(BigInt),
    Bool(bool),
    StringLiteral(String),
    StringLen,
    StringConcat,
    /// Free symbol from Choose or a spec decl.
    Var(String),
    Not,
    And,
    Or,
    Implies,
    Ite,
    Eq,
    Lt,
    Le,
    Add,
    Sub,
    Mul,
    /// Truncates toward zero like Go.
    Quo,
    Rem,
    Neg,
    BitAnd,
    BitOr,
    BitXor,
    BitAndNot,
    BitNot,
    Shl,
    Shr,
    /// From the child's type to this term's type.
    Convert,
    ConstArray,
    /// Snapshot: backing, zero array, offset, length, non-nil.
    SliceView,
    /// Overlapping copy: source, destination, from, to, count.
    SliceCopy,
    Select,
    Store,
    /// Uninterpreted function application, e.g. `$opaque.*` for `opaque_function` calls.
    Apply(String),
    Raw(RawId),
}

/// Owns the interned `TermTable` (pinning `TRUE` at 0 and `FALSE` at 1) and constant-folding smart constructors.
pub(crate) struct Terms {
    pub table: TermTable,
    choose_count: u32,
}

impl Terms {
    pub fn new() -> Self {
        let mut table = TermTable::new();
        let true_id = intern(&mut table, TermOp::Bool(true), Ty::Bool, vec![]);
        let false_id = intern(&mut table, TermOp::Bool(false), Ty::Bool, vec![]);
        debug_assert_eq!(true_id, TRUE);
        debug_assert_eq!(false_id, FALSE);
        Self {
            table,
            choose_count: 0,
        }
    }

    pub fn intern(&mut self, op: TermOp, ty: Ty, args: impl Into<Vec<TermId>>) -> TermId {
        intern(&mut self.table, op, ty, args.into())
    }

    pub fn node(&self, id: TermId) -> &Term {
        &self.table[id.0 as usize]
    }

    pub fn ty(&self, id: TermId) -> &Ty {
        &self.node(id).ty
    }

    pub fn bool_term(b: bool) -> TermId {
        if b { TRUE } else { FALSE }
    }

    pub fn math_int(&mut self, n: impl Into<BigInt>) -> TermId {
        self.intern(TermOp::Int(n.into()), Ty::MathInt, [])
    }

    pub fn int_lit(&mut self, mut value: BigInt, ty: Ty) -> TermId {
        if let Ty::Int { bits, signed } = ty
            && let Some((modulus, half)) = int_range(bits)
        {
            value %= &modulus;
            if value < BigInt::ZERO {
                value += &modulus;
            }
            if signed && value >= half {
                value -= modulus;
            }
        }
        self.intern(TermOp::Int(value), ty, [])
    }

    pub fn fresh_var(&mut self, ty: Ty) -> TermId {
        // Leading '$' avoids collisions with Go identifiers and pre_*/post_* raw bindings.
        let sym = format!("$choose_{}", self.choose_count);
        self.choose_count += 1;
        self.intern(TermOp::Var(sym), ty, [])
    }

    pub fn implies(&mut self, path: TermId, term: TermId) -> TermId {
        if path == TRUE {
            term
        } else {
            self.intern(TermOp::Implies, Ty::Bool, [path, term])
        }
    }

    pub fn not(&mut self, a: TermId) -> TermId {
        match self.node(a).op {
            TermOp::Bool(true) => FALSE,
            TermOp::Bool(false) => TRUE,
            TermOp::Not => self.node(a).args[0],
            _ => self.intern(TermOp::Not, Ty::Bool, [a]),
        }
    }

    pub fn and(&mut self, a: TermId, b: TermId) -> TermId {
        if a == FALSE || b == FALSE {
            FALSE
        } else if a == TRUE || a == b {
            b
        } else if b == TRUE {
            a
        } else {
            self.fold_op(TermOp::And, Ty::Bool, vec![a, b])
        }
    }

    pub fn or(&mut self, a: TermId, b: TermId) -> TermId {
        if a == TRUE || b == TRUE {
            TRUE
        } else if a == FALSE || a == b {
            b
        } else if b == FALSE {
            a
        } else {
            self.intern(TermOp::Or, Ty::Bool, [a, b])
        }
    }

    pub fn ite(&mut self, c: TermId, y: TermId, n: TermId) -> TermId {
        if c == TRUE || y == n {
            y
        } else if c == FALSE {
            n
        } else if y == TRUE && n == FALSE {
            c
        } else {
            self.intern(TermOp::Ite, self.ty(y).clone(), [c, y, n])
        }
    }

    pub fn scalar_zero(&mut self, ty: Ty) -> Result<TermId, VcError> {
        let op = match &ty {
            Ty::Bool => return Ok(FALSE),
            Ty::Str => TermOp::StringLiteral(String::new()),
            Ty::Sort(name) => TermOp::Var(format!("$nil_{name}")),
            Ty::Int { .. } | Ty::MathInt => TermOp::Int(BigInt::ZERO),
            Ty::Array { .. } => return invalid_ir!("expected scalar type"),
        };
        Ok(self.intern(op, ty, []))
    }

    pub fn string_literal(&mut self, hex: &str) -> Result<TermId, VcError> {
        if !hex.len().is_multiple_of(2)
            || !hex
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return invalid_ir!("string literal requires lowercase hex bytes");
        }
        Ok(self.intern(TermOp::StringLiteral(hex.into()), Ty::Str, []))
    }

    /// Returns the uninterpreted function name only when this addition needs an assumption.
    pub fn string_concat(&mut self, x: TermId, y: TermId) -> (TermId, Option<&'static str>) {
        const CONCAT: &str = "$str_concat";
        // Bound eager copies during repeated doubling. Each byte uses two hex digits.
        const MAX_HEX: usize = 2 * 4096;
        match (&self.node(x).op, &self.node(y).op) {
            (TermOp::StringLiteral(a), _) if a.is_empty() => (y, None),
            (_, TermOp::StringLiteral(b)) if b.is_empty() => (x, None),
            (TermOp::StringLiteral(a), TermOp::StringLiteral(b))
                if a.len() + b.len() <= MAX_HEX =>
            {
                (
                    self.intern(TermOp::StringLiteral(format!("{a}{b}")), Ty::Str, []),
                    None,
                )
            }
            (TermOp::StringLiteral(_), TermOp::StringLiteral(_)) => (
                self.intern(TermOp::Apply(CONCAT.into()), Ty::Str, [x, y]),
                Some(CONCAT),
            ),
            (TermOp::Apply(name), _) | (_, TermOp::Apply(name)) if name == CONCAT => (
                self.intern(TermOp::Apply(CONCAT.into()), Ty::Str, [x, y]),
                Some(CONCAT),
            ),
            _ => (self.intern(TermOp::StringConcat, Ty::Str, [x, y]), None),
        }
    }

    /// Only strings have a unique value of length zero. An opaque slice may be empty and non-nil.
    pub fn scalar_len(&mut self, value: TermId) -> Result<(TermId, Option<TermId>), VcError> {
        if let TermOp::StringLiteral(hex) = &self.node(value).op {
            return Ok((self.int_lit((hex.len() / 2).into(), GO_INT), None));
        }
        let (op, zero_rule) = match self.ty(value) {
            Ty::Str => (TermOp::StringLen, TermOp::Eq),
            Ty::Sort(name) => (TermOp::Apply(format!("$ext_len_{name}")), TermOp::Implies),
            _ => return invalid_ir!("invalid Len operand"),
        };
        let len = self.intern(op, GO_INT, [value]);
        let zero = self.int_lit(0.into(), GO_INT);
        let max = self.int_lit(i64::MAX.into(), GO_INT);
        let non_neg = self.intern(TermOp::Le, Ty::Bool, [zero, len]);
        let bounded = self.intern(TermOp::Le, Ty::Bool, [len, max]);
        let empty = self.scalar_zero(self.ty(value).clone())?;
        let is_empty = self.eq(value, empty);
        let zero_len = self.eq(len, zero);
        let consistent = self.intern(zero_rule, Ty::Bool, [is_empty, zero_len]);
        let in_range = self.and(non_neg, bounded);
        Ok((len, Some(self.and(in_range, consistent))))
    }

    pub fn const_array(&mut self, zero: TermId) -> TermId {
        let ty = Ty::Array {
            index: Box::new(Ty::MathInt),
            elem: Box::new(self.ty(zero).clone()),
        };
        self.intern(TermOp::ConstArray, ty, [zero])
    }

    pub fn eq(&mut self, a: TermId, b: TermId) -> TermId {
        self.fold_op(TermOp::Eq, Ty::Bool, vec![a, b])
    }

    pub fn lt(&mut self, a: TermId, b: TermId) -> TermId {
        self.fold_op(TermOp::Lt, Ty::Bool, vec![a, b])
    }

    pub fn select(&mut self, arr: TermId, idx: TermId) -> Result<TermId, VcError> {
        self.array_op(TermOp::Select, &[arr, idx])
    }

    pub fn store(&mut self, arr: TermId, idx: TermId, val: TermId) -> Result<TermId, VcError> {
        self.array_op(TermOp::Store, &[arr, idx, val])
    }

    fn array_op(&mut self, op: TermOp, args: &[TermId]) -> Result<TermId, VcError> {
        let array = self.ty(args[0]);
        let ty = if op == TermOp::Select {
            let Ty::Array { elem, .. } = array else {
                return invalid_ir!("expected array term");
            };
            elem.as_ref()
        } else {
            array
        };
        if let Some(i) = self.table.get_index_of(&(&op, ty, args)) {
            return Ok(TermId(i as u32));
        }
        Ok(self.intern(op, ty.clone(), args))
    }

    /// Folds concrete expressions and contradictory guards before following a branch or loop.
    pub fn fold_op(&mut self, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
        let value = match args.as_slice() {
            [x] if op == TermOp::Convert
                && let TermOp::Int(n) = &self.node(*x).op =>
            {
                n.clone()
            }
            [x, y] => {
                let (a, b) = (self.node(*x), self.node(*y));
                if op == TermOp::And
                    && (a.op == TermOp::Not && a.args == [*y]
                        || b.op == TermOp::Not && b.args == [*x])
                {
                    return FALSE;
                }
                let (TermOp::Int(a), TermOp::Int(b)) = (&a.op, &b.op) else {
                    return self.intern(op, ty, args);
                };
                match op {
                    TermOp::Eq => return Self::bool_term(a == b),
                    TermOp::Lt => return Self::bool_term(a < b),
                    TermOp::Le => return Self::bool_term(a <= b),
                    TermOp::Add => a + b,
                    TermOp::Sub => a - b,
                    TermOp::Mul => a * b,
                    TermOp::BitAnd => a & b,
                    TermOp::Rem if *b != BigInt::ZERO => a % b,
                    _ => return self.intern(op, ty, args),
                }
            }
            _ => return self.intern(op, ty, args),
        };
        if matches!(ty, Ty::Int { bits: 1.., .. } | Ty::MathInt) {
            self.int_lit(value, ty)
        } else {
            self.intern(op, ty, args)
        }
    }

    /// Lowers an IR `Op` into canonical `TermOp`s, eliding no-op widenings and folding constants.
    pub fn eval_op(
        &mut self,
        op: Op,
        res_ty: Ty,
        mut args: Vec<TermId>,
    ) -> Result<TermId, VcError> {
        // Ne, Gt and Ge canonicalize to Not(Eq), and Lt or Le with swapped operands.
        let (top, ty) = match op {
            Op::Add => (TermOp::Add, res_ty),
            Op::Sub => (TermOp::Sub, res_ty),
            Op::Mul => (TermOp::Mul, res_ty),
            Op::Quo => (TermOp::Quo, res_ty),
            Op::Rem => (TermOp::Rem, res_ty),
            Op::Convert => {
                if let [arg] = args.as_slice() {
                    if matches!(res_ty, Ty::Bool | Ty::Str | Ty::Sort(_))
                        && self.ty(*arg) == &res_ty
                    {
                        return Ok(*arg);
                    }
                    // Widening keeps every value in range, so no wrap is needed.
                    if let Ty::Int {
                        bits: to,
                        signed: ts,
                    } = res_ty
                        && !matches!(self.node(*arg).op, TermOp::Int(_))
                        && let Ty::Int {
                            bits: from,
                            signed: fs,
                        } = *self.ty(*arg)
                        && (fs == ts && from <= to || !fs && ts && from < to)
                    {
                        return Ok(*arg);
                    }
                }
                (TermOp::Convert, res_ty)
            }
            Op::And => (TermOp::BitAnd, res_ty),
            Op::Or => (TermOp::BitOr, res_ty),
            Op::Xor => (TermOp::BitXor, res_ty),
            Op::AndNot => (TermOp::BitAndNot, res_ty),
            Op::Shr => (TermOp::Shr, res_ty),
            Op::Shl => (TermOp::Shl, res_ty),
            Op::Com => (TermOp::BitNot, res_ty),
            Op::Neg => (TermOp::Neg, res_ty),
            Op::Eq => (TermOp::Eq, Ty::Bool),
            Op::Ne => {
                let eq = self.fold_op(TermOp::Eq, Ty::Bool, args);
                return Ok(self.not(eq));
            }
            Op::Lt => (TermOp::Lt, Ty::Bool),
            Op::Le => (TermOp::Le, Ty::Bool),
            Op::Gt | Op::Ge => {
                if args.len() != 2 {
                    return invalid_ir!("{op:?} expects 2 operands");
                }
                args.swap(0, 1);
                (if op == Op::Gt { TermOp::Lt } else { TermOp::Le }, Ty::Bool)
            }
            Op::Not => (TermOp::Not, Ty::Bool),
            other => return unsupported!("eval op {other:?}"),
        };
        Ok(self.fold_op(top, ty, args))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_string_doubling_stays_compact() {
        let mut terms = Terms::new();
        let mut s = terms.string_literal("61").unwrap();
        for step in 1..=34 {
            let (next, assumption) = terms.string_concat(s, s);
            assert_eq!(assumption.is_some(), step > 12);
            s = next;
        }
        let empty = terms.string_literal("").unwrap();
        assert_eq!(terms.string_concat(s, empty), (s, None));
    }

    #[test]
    fn length_zero_identifies_only_the_empty_string() {
        let mut terms = Terms::new();
        for (ty, rule) in [
            (Ty::Str, TermOp::Eq),
            (Ty::Sort("Values".into()), TermOp::Implies),
        ] {
            let value = terms.fresh_var(ty.clone());
            let (length, constraint) = terms.scalar_len(value).unwrap();
            let zero = terms.scalar_zero(ty).unwrap();
            let is_zero = terms.eq(value, zero);
            let n = terms.int_lit(0.into(), GO_INT);
            let zero_len = terms.eq(length, n);
            let expected = terms.intern(rule, Ty::Bool, [is_zero, zero_len]);
            assert!(terms.node(constraint.unwrap()).args.contains(&expected));
        }
    }

    #[test]
    fn new_terms_reserves_boolean_ids() {
        let terms = Terms::new();
        assert_eq!(terms.node(TRUE).op, TermOp::Bool(true));
        assert_eq!(terms.node(FALSE).op, TermOp::Bool(false));
    }
}
