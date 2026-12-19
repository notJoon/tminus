//! Immutable symbolic term DAG. A term's index in [`TermTable`] is its [`TermId`].

use std::ops::Index;

use indexmap::IndexSet;
use num_bigint::BigInt;

use crate::RawId;

id!(
    /// Index into a [`TermTable`].
    TermId
);

/// Append-only interned term table. Once a [`Term`] is inserted, its [`TermId`] is stable.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TermTable(IndexSet<Term>);

impl TermTable {
    /// Creates an empty term table.
    pub fn new() -> Self {
        Self(IndexSet::new())
    }

    /// Returns the [`TermId`] of `Term { op, ty, args }`, inserting it if not already present.
    pub fn intern(&mut self, op: TermOp, ty: Ty, args: impl Into<Vec<TermId>>) -> TermId {
        let (idx, _) = self.0.insert_full(Term {
            op,
            ty,
            args: args.into(),
        });
        TermId(idx as u32)
    }

    /// Looks up a term by [`TermId`], returning `None` if out of bounds.
    pub fn get(&self, id: TermId) -> Option<&Term> {
        self.0.get_index(id.index())
    }

    /// Looks up an existing term without allocating owned arguments.
    pub fn get_index_of(&self, op: &TermOp, ty: &Ty, args: &[TermId]) -> Option<TermId> {
        self.0
            .get_index_of(&(op, ty, args))
            .map(|i| TermId(i as u32))
    }

    /// Returns the number of interned terms.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` if no terms have been interned.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Iterates over all `(TermId, &Term)` pairs in insertion order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (TermId, &Term)> {
        self.0
            .iter()
            .enumerate()
            .map(|(i, t)| (TermId(i as u32), t))
    }
}

impl Index<TermId> for TermTable {
    type Output = Term;

    fn index(&self, id: TermId) -> &Self::Output {
        &self.0[id.index()]
    }
}

/// Modulus `2^bits` and half range `2^(bits-1)` of an integer width, or `None` for width 0.
pub fn int_range(bits: u16) -> Option<(BigInt, BigInt)> {
    let bits = usize::from(bits.checked_sub(1)?);
    let half = BigInt::from(1u8) << bits;
    Some((&half << 1u8, half))
}

/// Interned symbolic term node. Equality key is `op`, `ty`, and `args`.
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
    /// Uninterpreted sort such as `Ext_N` or `Func_N`.
    Sort(String),
}

/// Whether `hex` is the canonical byte encoding used by [`TermOp::StringLiteral`].
pub fn is_string_literal_hex(hex: &str) -> bool {
    let has_even_length = hex.len().is_multiple_of(2);
    let has_only_lowercase_hex_digits = hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    has_even_length && has_only_lowercase_hex_digits
}

/// Operator tag of a [`Term`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TermOp {
    Int(BigInt),
    Bool(bool),
    StringLiteral(String),
    StringLen,
    StringConcat,
    StringIndex,
    StringSlice,
    /// Free symbol from `Choose` or a spec declaration.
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
    /// Converts from the child's type to this term's type.
    Convert,
    ConstArray,
    /// Wraps each element of an integer array to its Go fixed-width domain.
    DomainArray,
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
