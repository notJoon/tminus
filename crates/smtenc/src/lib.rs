//! Encodes VerificationConditions into an SmtQuery.

use std::collections::HashMap;

use num_bigint::BigInt;
use vcgen::term::TermId;
use vcgen::{AssumptionId, ObligationId, RawId};

/// Requested SMT representation of a term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Repr {
    /// Int for integers, otherwise the term's own sort.
    Natural,
    BitVec(u16),
}

/// Optimization facts. An empty table gives the baseline encoding.
#[derive(Clone, Debug, Default)]
pub struct Bounds {
    pub non_neg: bool,
    pub min: Option<BigInt>,
    pub max: Option<BigInt>,
    /// Lower bound on trailing zero bits.
    pub low_zeros: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncoderConfig {
    pub use_bounds: bool,
}

#[derive(Debug)]
pub struct Encoder {
    pub config: EncoderConfig,
    pub bounds: HashMap<TermId, Bounds>,
    pub memo: HashMap<(TermId, Repr), String>,
    /// Declarations and definitions in emission order.
    pub decls: Vec<String>,
}

/// One solver query. A `sat` verdict belongs to the whole set of included
/// obligations, not to a single one.
#[derive(Debug)]
pub struct SmtQuery {
    pub spec: String,
    pub logic: String,
    /// Declarations, definitions and asserts without `(check-sat)`.
    pub body: String,
    pub obligations: Vec<ObligationId>,
    pub assumptions: Vec<AssumptionId>,
    pub raws: Vec<RawId>,
    pub config: EncoderConfig,
}
