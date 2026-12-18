//! Verification-condition output types shared between VC generation, SMT encoding, and the runner.

use std::collections::BTreeMap;

use crate::ir::{self, BindRole, ContractId, FuncId, Span, SpecPath, StmtId, TrapKind, TypeId};
use crate::term::{Term, TermId, TermTable};

id!(
    /// Index into [`VerificationConditions::obligations`].
    ObligationId,
    /// Index into [`VerificationConditions::assumptions`].
    AssumptionId,
    /// Index into [`VerificationConditions::raws`].
    RawId
);

/// Witness edge linking a contract result term to the applied predicate term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractWitness {
    pub result: TermId,
    pub predicate: TermId,
}

/// Output of verification-condition generation for one [`ir::Spec`].
#[derive(Debug)]
pub struct VerificationConditions {
    /// Applied contracts, including predicates without a result-to-predicate witness edge.
    pub applied_contracts: BTreeMap<ContractId, Vec<ContractWitness>>,
    pub model_values: Vec<ModelValue>,
    pub call_assumptions: Vec<CallAssumption>,
    pub spec: String,
    pub smt_defs: Vec<String>,
    pub terms: TermTable,
    pub raws: Vec<RawSmt>,
    pub assumptions: Vec<Assumption>,
    pub obligations: Vec<Obligation>,
}

impl VerificationConditions {
    /// Looks up a [`Term`] by [`TermId`].
    pub fn term(&self, id: TermId) -> Option<&Term> {
        self.terms.get(id)
    }

    /// Looks up an [`Obligation`] by [`ObligationId`].
    pub fn obligation(&self, id: ObligationId) -> Option<&Obligation> {
        self.obligations.get(id.index())
    }

    /// Looks up an [`Assumption`] by [`AssumptionId`].
    pub fn assumption(&self, id: AssumptionId) -> Option<&Assumption> {
        self.assumptions.get(id.index())
    }

    /// Looks up a [`RawSmt`] escape by [`RawId`].
    pub fn raw(&self, id: RawId) -> Option<&RawSmt> {
        self.raws.get(id.index())
    }
}

/// Symbolic value recorded for counterexample witness extraction.
#[derive(Debug)]
pub struct ModelValue {
    pub scope: WitnessScope,
    pub ty: TypeId,
    pub name: String,
    pub term: TermId,
    pub active: TermId,
}

/// Visibility scope of a [`ModelValue`] in counterexample witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessScope {
    Reachable,
    Input,
    Claim(usize),
}

/// Target of a [`CallAssumption`].
#[derive(Debug, PartialEq, Eq)]
pub enum CallTarget {
    Contract(ContractId),
    Named(String),
}

/// Classification of a soundness assumption introduced during symbolic execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CallAssumptionKind {
    Opaque,
    OpaqueFunction,
    InterfaceSummary { exceeded_limit: Option<usize> },
    Extern,
    RecursionCutoff,
    Contract,
    Uninterpreted,
    Implementors,
    InferredImplementors,
}

impl CallAssumptionKind {
    /// Stable wire/report label for this assumption kind.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Opaque => "opaque",
            Self::OpaqueFunction => "opaque_function",
            Self::InterfaceSummary { .. } => "interface_summary",
            Self::Extern => "extern",
            Self::RecursionCutoff => "recursion_cutoff",
            Self::Contract => "contract",
            Self::Uninterpreted => "uninterpreted",
            Self::Implementors => "implementors",
            Self::InferredImplementors => "inferred_implementors",
        }
    }

    /// Returns the exceeded implementor limit if this is a truncated interface summary.
    pub const fn implementor_limit(self) -> Option<usize> {
        match self {
            Self::InterfaceSummary { exceeded_limit } => exceeded_limit,
            _ => None,
        }
    }
}

/// Recorded abstraction boundary or soundness premise encountered along a reachable path.
#[derive(Debug)]
pub struct CallAssumption {
    pub kind: CallAssumptionKind,
    pub target: CallTarget,
    pub origin: Origin,
    pub predicate: Option<String>,
}

/// Holds on every path of the harness, e.g. preconditions and declaration domains.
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

/// Category of a proof [`Obligation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObligationKind {
    Trap(TrapKind),
    LoopExhaustion,
    Postcondition,
}

/// Function-scoped provenance of a generated VC item.
#[derive(Clone, Debug)]
pub struct Origin {
    pub func: FuncId,
    pub stmt: StmtId,
    pub span: Option<Span>,
    pub spec: Option<SpecPath>,
}

impl Origin {
    /// Formats a human-readable source or spec location using the program file table.
    pub fn location(&self, files: &[ir::File]) -> String {
        if let Some(span) = self.span {
            let path = files
                .get(span.file.index())
                .map_or("<unknown>", |f| &f.path);
            format!("{path}:{}:{}", span.line, span.col)
        } else if let Some(spec) = &self.spec {
            format!("{}:{}", spec.spec, spec.field)
        } else {
            format!("func#{}@stmt#{}", self.func.0, self.stmt.0)
        }
    }
}

/// A raw SMT escape. Raw terms take the bound terms as args in `binds` order.
#[derive(Debug)]
pub struct RawSmt {
    pub text: String,
    pub binds: Vec<RawBind>,
    pub origin: Origin,
}

/// Metadata for one argument bound into a [`RawSmt`] expression.
#[derive(Debug)]
pub struct RawBind {
    pub ty: Option<TypeId>,
    pub name: String,
    pub role: BindRole,
    pub referenced: bool,
}
