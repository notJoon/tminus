//! Immutable term DAG. A term's index in the table is its TermId.

use indexmap::IndexSet;
use num_bigint::BigInt;

use crate::RawId;

id!(TermId);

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

/// Go level types. The encoder picks Int, BitVec or Array sorts.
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SliceWindow {
    Nil,
    Elements { offset: u64, len: u64 },
}

impl SliceWindow {
    pub(crate) fn offset_and_len(self) -> (u64, u64) {
        match self {
            Self::Nil => (0, 0),
            Self::Elements { offset, len } => (offset, len),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TermOp {
    Int(BigInt),
    Bool(bool),
    StringLiteral(String),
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
    /// A zero-padded, zero-based snapshot of a concrete slice window.
    SliceView(SliceWindow),
    Select,
    Store,
    /// Uninterpreted function such as sha256_* or b32_byte.
    Apply(String),
    Raw(RawId),
}
