//! Immutable term DAG. A term's index in the table is its TermId.

use indexmap::IndexSet;
use num_bigint::BigInt;

use crate::RawId;

id!(TermId);

/// Append only during one query, so `insert_full` indexes are stable TermIds.
pub type TermTable = IndexSet<Term>;

/// Equality key is op, type and children. Origins live on obligations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Term {
    pub op: TermOp,
    pub ty: Ty,
    pub args: Vec<TermId>,
}

/// Go level types. The encoder picks Int, BitVec or Array sorts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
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

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TermOp {
    Int(BigInt),
    Bool(bool),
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
    Select,
    Store,
    /// Uninterpreted function such as sha256_* or b32_byte.
    Apply(String),
    Raw(RawId),
}
