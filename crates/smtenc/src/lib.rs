//! Encodes [`tminus_ir::VerificationConditions`] into an [`SmtQuery`] in SMT-LIB2 format.
//!
//! The primary entry point is [`encode`], which is a pure function with no I/O or global state.
//! Callers pass the resulting [`SmtQuery`] to a solver (such as `smtsolve`), inspect counterexample
//! probes via [`SmtQuery::probe`], and narrow iterative searches via [`violation_goal`].
//!
//! # Example
//!
//! ```
//! use smtenc::{EncoderConfig, encode};
//! use tminus_ir::term::{TermOp, TermTable, Ty};
//! use tminus_ir::{VerificationConditions};
//!
//! let mut terms = TermTable::new();
//! terms.intern(TermOp::Bool(true), Ty::Bool, []);
//! let vc = VerificationConditions {
//!     private_inputs: Default::default(),
//!     spec: "example".into(),
//!     terms,
//!     obligations: vec![],
//!     smt_defs: vec![],
//!     model_values: vec![],
//!     replay: None,
//!     assumptions: vec![],
//!     raws: vec![],
//!     call_assumptions: vec![],
//!     applied_contracts: Default::default(),
//! };
//!
//! let query = encode(&vc, EncoderConfig::default()).unwrap();
//! assert_eq!(query.logic(), Some("ALL"));
//! assert!(query.witnesses.is_empty());
//! ```

mod arith;
mod decls;
mod encode;
mod witness;

use std::fmt;

use tminus_ir::ir::TypeId;
use tminus_ir::{AssumptionId, ObligationId, RawId};

pub use decls::STRING_LEN;
pub use encode::{PredicateChecks, encode, predicate_checks};
pub use witness::violation_goal;

/// First line of a predicate, truncated for display in diagnostics.
pub fn predicate_preview(text: &str) -> String {
    let mut lines = text.trim().lines();
    let mut chars = lines.next().unwrap_or_default().chars();
    let mut preview: String = chars.by_ref().take(64).collect();
    if chars.next().is_some() || lines.next().is_some() {
        preview.push('…');
    }
    preview
}

/// Configuration controlling how [`encode`] filters obligations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncoderConfig {
    /// When `false`, ordinary safety trap obligations are omitted from the encoded query goal and witnesses.
    /// Defaults to `true`.
    pub check_safety: bool,
}

impl Default for EncoderConfig {
    fn default() -> Self {
        Self { check_safety: true }
    }
}

/// Typed index into [`SmtQuery::probes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProbeId(pub usize);

impl ProbeId {
    /// Returns the underlying 0-based index into [`SmtQuery::probes`].
    pub fn index(self) -> usize {
        self.0
    }
}

impl fmt::Display for ProbeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Solver constant and hex-encoded Go bytes for a string literal in [`SmtQuery`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StringLiteral {
    /// Declared SMT-LIB2 constant name (e.g. `$lit_3`).
    pub name: String,
    /// Even-length lowercase hex encoding of the Go string bytes.
    pub hex: String,
}

/// One encoded SMT-LIB2 solver query.
///
/// A `sat` verdict belongs to the whole set of included obligations in [`Self::witnesses`],
/// not to a single obligation. Use [`violation_goal`] to rebuild the goal when narrowing follow-up
/// searches to a subset of [`Self::witnesses`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmtQuery {
    /// String literal constants declared in [`Self::body`] and their hex-encoded Go bytes.
    pub string_literals: Vec<StringLiteral>,
    /// Name of the verified spec from [`tminus_ir::VerificationConditions::spec`].
    pub spec: String,
    /// SMT-LIB2 logic name (currently `"ALL"`).
    pub logic: String,
    /// Declarations, premises, and witness probe definitions, without `(set-logic ...)` or
    /// `(check-sat)`. Callers may append assertions; they constrain both the query and any
    /// premise-vacuity recheck.
    pub body: String,
    /// Assertion that at least one obligation in [`Self::witnesses`] fails.
    pub goal: String,
    /// Per-obligation witness metadata referencing [`Self::probes`].
    pub witnesses: Vec<Witness>,
    /// Native playback inputs referencing [`Self::probes`], present when the VC requests replay.
    pub replay: Option<Result<Vec<tminus_ir::ReplayInput<ProbeId>>, String>>,
    /// Nullary probe constant names declared in [`Self::body`], indexed by [`ProbeId`].
    pub probes: Vec<String>,
    /// Assumption IDs encoded into [`Self::body`].
    pub assumptions: Vec<AssumptionId>,
    /// Raw SMT escape IDs present in the source VC.
    pub raws: Vec<RawId>,
    /// Encoder configuration used to produce this query.
    pub config: EncoderConfig,
}

impl SmtQuery {
    /// Returns the SMT-LIB2 logic name, or `None` if the name is empty.
    pub fn logic(&self) -> Option<&str> {
        (!self.logic.is_empty()).then_some(self.logic.as_str())
    }

    /// Looks up the SMT-LIB2 probe symbol name for `id`.
    pub fn probe(&self, id: ProbeId) -> Option<&str> {
        self.probes.get(id.index()).map(String::as_str)
    }
}

/// Counterexample witness metadata for a single included obligation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// A reachable unsupported site takes precedence over ordinary violations.
    pub unsupported: bool,
    /// Obligation in the source [`tminus_ir::VerificationConditions`].
    pub obligation: ObligationId,
    /// Boolean probe indicating whether this obligation holds in a model.
    pub holds: ProbeId,
    /// Reachable bindings and execution values to report if this obligation fails.
    pub values: Vec<WitnessValue>,
}

/// One named value reported in a counterexample for a [`Witness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessValue {
    /// Display name for the value in counterexample output.
    pub name: String,
    /// Probe constant whose model interpretation holds this value.
    pub probe: ProbeId,
    /// How the solver model should interpret [`Self::probe`].
    pub source: WitnessSource,
}

/// Distinguishes raw predicate bindings, slice views, and guarded execution values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessSource {
    /// Raw SMT predicate binding with an optional Go type for rendering.
    Binding(Option<TypeId>),
    /// Slice view backed by an array probe plus separate length and non-nil probes.
    Slice {
        ty: TypeId,
        len: ProbeId,
        non_nil: ProbeId,
        guard: Option<ProbeId>,
    },
    /// Execution-trace value active only when `guard` evaluates to `true`.
    Execution { ty: TypeId, guard: ProbeId },
}

/// Error returned by [`encode`] when a [`tminus_ir::VerificationConditions`] cannot be encoded.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EncodeError {
    /// Two raw SMT escapes bound the same symbol name to different terms or roles.
    #[error("conflicting binding for raw symbol {name}: bound to different terms or roles")]
    ConflictingBinding { name: String },
    /// A variable, function, or raw binding name is not a valid SMT-LIB2 simple symbol.
    #[error(
        "invalid SMT identifier {0:?} (must be non-empty, not start with a digit, and use SMT-LIB2 simple-symbol characters)"
    )]
    InvalidBindingName(String),
    /// The input VC violates structural invariants (out-of-range ID, arity, type, or DAG order).
    #[error("invalid VC: {0}")]
    InvalidVc(String),
    /// The input VC uses a type or feature not supported by the SMT encoder.
    #[error("unsupported encoding feature: {0}")]
    Unsupported(String),
}
