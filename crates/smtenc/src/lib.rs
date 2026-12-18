//! Encodes VerificationConditions into an SmtQuery.

mod arith;
mod encode;
mod witness;

use tminus_ir::ir::TypeId;
use tminus_ir::{AssumptionId, ObligationId, RawId};

pub use encode::{STRING_LEN, encode};
pub use witness::violation_goal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncoderConfig {
    /// When false, trap obligations are generated but left out of the query.
    pub check_safety: bool,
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
    pub name: String,
    pub probe: usize,
    pub source: WitnessSource,
}

/// Raw predicate bindings and guarded execution values use different interface tags.
#[derive(Clone, Copy, Debug)]
pub enum WitnessSource {
    Binding(Option<TypeId>),
    Slice {
        ty: TypeId,
        len: usize,
        non_nil: usize,
    },
    Execution {
        ty: TypeId,
        guard: usize,
    },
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
