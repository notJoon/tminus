//! Encodes VerificationConditions into an SmtQuery.

mod encode;

use std::collections::HashMap;

use num_bigint::BigInt;
use vcgen::term::TermId;
use vcgen::{AssumptionId, ObligationId, RawId};

pub use encode::encode;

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
    /// When false, trap obligations are generated but left out of the query.
    pub check_safety: bool,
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
    /// Solver constant and hex-encoded Go bytes.
    pub string_literals: Vec<(String, String)>,
    pub spec: String,
    pub logic: String,
    /// Premises and witness probe definitions, without `(check-sat)`. Callers may
    /// append assertions; they constrain both the query and the vacuity recheck.
    pub body: String,
    /// Assertion that at least one included obligation fails.
    pub goal: String,
    pub witnesses: Vec<Witness>,
    /// Names of nullary declarations, indexed by the witnesses.
    pub probes: Vec<String>,
    pub assumptions: Vec<AssumptionId>,
    pub raws: Vec<RawId>,
    pub config: EncoderConfig,
}

#[derive(Debug)]
pub struct Witness {
    pub obligation: ObligationId,
    pub holds: usize,
    pub values: Vec<WitnessValue>,
}

#[derive(Debug)]
pub struct WitnessValue {
    pub slice: Option<vcgen::term::SliceWindow>,
    pub ty: Option<vcgen::ir::TypeId>,
    pub name: String,
    pub probe: usize,
    pub guard: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EncodeError {
    #[error("conflicting binding for raw symbol {name}")]
    ConflictingBinding { name: String },
    #[error("invalid raw symbol name {0:?}")]
    InvalidBindingName(String),
    #[error("invalid VC: {0}")]
    InvalidVc(String),
    #[error("unsupported encoding feature: {0}")]
    Unsupported(String),
}
