//! Reads a CheckedProgram and generates VerificationConditions.

macro_rules! id {
    ($($name:ident),* $(,)?) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize)]
        #[serde(transparent)]
        pub struct $name(pub u32);
    )*};
}

pub mod ir;
pub mod state;
pub mod term;

mod exec;

use ir::{FuncId, Span, SpecPath, StmtId, TrapKind};
use term::{TermId, TermTable};

pub use exec::generate;

id!(ObligationId, AssumptionId, RawId);

/// Output of VC generation for one spec.
#[derive(Debug)]
pub struct VerificationConditions {
    pub model_values: Vec<ModelValue>,
    pub call_assumptions: Vec<CallAssumption>,
    pub spec: String,
    pub smt_defs: Vec<String>,
    pub terms: TermTable,
    pub raws: Vec<RawSmt>,
    pub assumptions: Vec<Assumption>,
    pub obligations: Vec<Obligation>,
}

#[derive(Debug)]
pub struct ModelValue {
    pub name: String,
    pub term: TermId,
    pub active: TermId,
}

impl Origin {
    pub fn location(&self, files: &[ir::File]) -> String {
        if let Some(span) = self.span {
            let path = files
                .get(span.file.0 as usize)
                .map_or("<unknown>", |f| &f.path);
            format!("{path}:{}:{}", span.line, span.col)
        } else if let Some(spec) = &self.spec {
            format!("{}:{}", spec.spec, spec.field)
        } else {
            format!("func#{}@stmt#{}", self.func.0, self.stmt.0)
        }
    }
}

#[derive(Debug)]
pub struct CallAssumption {
    pub implementor_limit: Option<usize>,
    pub kind: &'static str,
    pub target: String,
    pub origin: Origin,
    pub predicate: Option<String>,
}

/// Holds on every path of the harness, e.g. preconditions and decl domains.
#[derive(Debug)]
pub struct Assumption {
    pub term: TermId,
    pub origin: Origin,
}

/// Must be true on its path: `guard => predicate`. Two source sites that share
/// a term stay separate obligations.
#[derive(Debug)]
pub struct Obligation {
    pub kind: ObligationKind,
    pub guard: TermId,
    pub predicate: TermId,
    pub origin: Origin,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObligationKind {
    Trap(TrapKind),
    LoopExhaustion,
    /// Model capacity limits rather than Go panics.
    AppendBound,
    CopyBound,
    Postcondition,
}

#[derive(Clone, Debug)]
pub struct Origin {
    pub func: FuncId,
    pub stmt: StmtId,
    pub span: Option<Span>,
    pub spec: Option<SpecPath>,
}

/// A raw SMT escape. Raw terms take the bound terms as args in `binds` order.
#[derive(Debug)]
pub struct RawSmt {
    pub local_bindings: bool,
    pub text: String,
    pub binds: Vec<String>,
    pub origin: Origin,
}

// Keep token boundaries in sync with symbols in internal/lower/spec.go.
fn predicate_symbols(predicates: &[String]) -> std::collections::HashSet<&str> {
    predicates
        .iter()
        .flat_map(|p| p.split(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | '|')))
        .filter(|s| !s.is_empty())
        .collect()
}

impl RawSmt {
    pub fn symbols(&self) -> std::collections::HashSet<&str> {
        predicate_symbols(std::slice::from_ref(&self.text))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum VcError {
    #[error("unsupported IR version {0}")]
    UnsupportedVersion(u32),
    #[error("unsupported feature: {0}")]
    Unsupported(String),
    #[error("invalid IR: {0}")]
    InvalidIr(String),
}
