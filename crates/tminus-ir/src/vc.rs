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

/// Symbolic choices made for private fields and explicit premises on those choices.
#[derive(Debug, Default)]
pub struct PrivateInputChoices {
    /// Terms allocated while synthesizing each field, including its backing storage.
    pub term_ranges: BTreeMap<String, std::ops::Range<usize>>,
    pub premises: Vec<TermId>,
}

/// Output of verification-condition generation for one [`ir::Spec`].
#[derive(Debug)]
pub struct VerificationConditions {
    pub private_inputs: PrivateInputChoices,
    /// Applied contracts, including predicates without a result-to-predicate witness edge.
    pub applied_contracts: BTreeMap<ContractId, Vec<ContractWitness>>,
    pub model_values: Vec<ModelValue>,
    /// Initial inputs for native playback, present only when requested. Never part of the query.
    pub replay: Option<ReplayCapture>,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayScalar {
    Int,
    Bool,
    String,
}

/// Structure of one replayed input over solver references `T`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayShape<T> {
    Scalar(ReplayScalar, T),
    Array {
        elem: ReplayScalar,
        len: u64,
        term: T,
    },
    Struct(Vec<ReplayShape<T>>),
    /// The pointee is read through the selected object and is ignored for nil.
    Pointer {
        id: T,
        pointee: Box<ReplayShape<T>>,
    },
    Slice {
        elem: ReplayScalar,
        offset: T,
        len: T,
        cap: T,
        backings: Vec<ReplayBacking<T>>,
    },
}

impl<T> ReplayShape<T> {
    pub fn try_map<U, E>(
        &self,
        f: &mut impl FnMut(&T) -> Result<U, E>,
    ) -> Result<ReplayShape<U>, E> {
        Ok(match self {
            Self::Scalar(kind, t) => ReplayShape::Scalar(*kind, f(t)?),
            Self::Array { elem, len, term } => ReplayShape::Array {
                elem: *elem,
                len: *len,
                term: f(term)?,
            },
            Self::Struct(fields) => ReplayShape::Struct(
                fields
                    .iter()
                    .map(|field| field.try_map(f))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Pointer { id, pointee } => ReplayShape::Pointer {
                id: f(id)?,
                pointee: Box::new(pointee.try_map(f)?),
            },
            Self::Slice {
                elem,
                offset,
                len,
                cap,
                backings,
            } => ReplayShape::Slice {
                elem: *elem,
                offset: f(offset)?,
                len: f(len)?,
                cap: f(cap)?,
                backings: backings
                    .iter()
                    .map(|b| {
                        Ok(ReplayBacking {
                            object: b.object,
                            selected: f(&b.selected)?,
                            contents: f(&b.contents)?,
                        })
                    })
                    .collect::<Result<_, E>>()?,
            },
        })
    }
}

/// One candidate allocation of a replayed slice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayBacking<T> {
    pub object: usize,
    pub selected: T,
    /// Initial contents of the whole allocation.
    pub contents: T,
}

/// Initial value of one named harness input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayInput<T> {
    pub name: String,
    pub ty: TypeId,
    pub value: ReplayShape<T>,
}

/// Harness inputs, or why one of them has no replay shape, and the storage they can select.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayCapture {
    pub inputs: Result<Vec<ReplayInput<TermId>>, String>,
    /// Indexed by object ID minus one.
    pub objects: Vec<ReplayObject>,
}

/// Who owns a storage object that a replayed pointer or slice selects.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ReplayObject {
    /// Allocated for a harness input.
    Input,
    /// A variable of the scanned package.
    Global(String),
    /// Anything playback cannot name.
    #[default]
    Outside,
}

/// Concrete input value from one solver model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayValue {
    /// Decimal integer.
    Int(String),
    Bool(bool),
    Bytes(Vec<u8>),
    Array(Vec<ReplayValue>),
    Struct(Vec<ReplayValue>),
    /// Object ID and pointee, or nil.
    Pointer(Option<(u64, Box<ReplayValue>)>),
    Slice(Option<ReplaySlice>),
}

/// Slice window over the selected storage object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplaySlice {
    pub object: usize,
    pub offset: u64,
    pub len: u64,
    pub cap: u64,
    /// Allocation elements `0..offset + cap`.
    pub contents: Vec<ReplayValue>,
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
    pub reason: Option<String>,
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

impl ObligationKind {
    pub fn is_unsupported(self) -> bool {
        self == Self::Trap(TrapKind::Unsupported)
    }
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
