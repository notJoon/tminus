//! Mirror of the CheckedProgram JSON written by Go `internal/ir`.

use std::collections::{BTreeMap, BTreeSet};

use serde::Deserialize;

use crate::{CheckedProgram, IrError, at};

/// Supported wire format version of the lowered Go IR JSON.
pub const VERSION: u32 = 5;

// Go encodes nil slices and maps as null.
mod ne {
    use serde::{Deserialize, Deserializer};
    pub fn deserialize<'de, T: Deserialize<'de> + Default, D: Deserializer<'de>>(
        d: D,
    ) -> Result<T, D::Error> {
        Ok(Option::<T>::deserialize(d)?.unwrap_or_default())
    }
}

id!(
    /// Index into [`Program::contract_targets`].
    ContractId,
    /// Index into [`Program::files`].
    FileId,
    /// Index into [`Program::types`].
    TypeId,
    /// Index into [`Program::funcs`].
    FuncId,
    /// Index into lowered package globals.
    GlobalId,
    /// Index into [`Func::locals`].
    LocalId,
    /// Index into [`Func::values`].
    ValueId,
    /// Forward-jump label identifier within a [`Func`].
    LabelId,
    /// Statement identifier within a [`Func`].
    StmtId
);

/// Deserialized lowered Go program. Validate with [`Program::validate`] (or load directly
/// via [`crate::parse_program`]) before passing to verification-condition generation.
#[derive(Debug, Deserialize)]
pub struct Program {
    pub version: u32,
    #[serde(default)]
    pub contract_targets: Vec<String>,
    #[serde(with = "ne")]
    pub files: Vec<File>,
    #[serde(with = "ne")]
    pub types: Vec<Type>,
    #[serde(default)]
    pub type_labels: BTreeMap<TypeId, String>,
    #[serde(with = "ne")]
    pub funcs: Vec<Func>,
    /// Package-level global variables in source declaration order.
    #[serde(with = "ne")]
    pub globals: Vec<GlobalDecl>,
    pub global_init: FuncId,
    #[serde(with = "ne")]
    pub init_funcs: Vec<FuncId>,
    #[serde(with = "ne")]
    pub specs: Vec<Spec>,
}

/// Package-level global variable declaration.
#[derive(Clone, Debug, Deserialize)]
pub struct GlobalDecl {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
    #[serde(default)]
    pub span: Option<Span>,
}

impl Program {
    /// Runs [`Program::check`] and wraps `self` in a [`CheckedProgram`].
    pub fn validate(self) -> Result<CheckedProgram, IrError> {
        crate::validate::validate(self)
    }

    /// Checks the wire version, spec harness IDs, contract references, and selected
    /// type and interface invariants. VC generation checks additional references
    /// as it uses them, including the global initializer and operands in executed statements.
    pub fn check(&self) -> Result<(), IrError> {
        crate::validate::check(self)
    }

    /// Looks up a type entry by [`TypeId`].
    pub fn ty(&self, id: TypeId) -> Result<&Type, IrError> {
        at(&self.types, id.0, "TypeId")
    }

    /// Unwraps a [`Type::Named`] wrapper to its concrete or interface representation.
    pub fn underlying(&self, id: TypeId) -> Result<&Type, IrError> {
        match self.ty(id)? {
            Type::Named { underlying, .. } => self.ty(*underlying),
            ty => Ok(ty),
        }
    }

    /// Looks up a lowered function by [`FuncId`].
    pub fn func(&self, id: FuncId) -> Result<&Func, IrError> {
        at(&self.funcs, id.0, "FuncId")
    }

    /// Looks up a spec by zero-based index.
    pub fn spec(&self, index: usize) -> Result<&Spec, IrError> {
        self.specs
            .get(index)
            .ok_or_else(|| IrError::InvalidIr(format!("spec index {index} out of range")))
    }

    /// Looks up a contract target name by [`ContractId`].
    pub fn contract_name(&self, id: ContractId) -> Result<&str, IrError> {
        at(&self.contract_targets, id.0, "ContractId").map(String::as_str)
    }

    /// Human-readable Go type name for diagnostics and closed-interface reports.
    pub fn type_label(&self, id: TypeId) -> String {
        if let Some(label) = self.type_labels.get(&id) {
            return label.clone();
        }
        match self.types.get(id.index()) {
            Some(Type::Named { name, .. }) => name.clone(),
            _ => format!("type#{}", id.0),
        }
    }
}

/// Source file entry referenced by [`Span::file`].
#[derive(Debug, Deserialize)]
pub struct File {
    pub path: String,
}

/// Source code span within a [`File`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
}

/// Location of a predicate or harness element inside a suite spec file.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Deserialize)]
pub struct SpecPath {
    pub spec: String,
    pub field: String,
}

/// Statement-level source provenance attached to each [`Stmt`] in the IR JSON.
#[derive(Clone, Debug, Deserialize)]
pub struct StmtOrigin {
    pub stmt: StmtId,
    pub span: Option<Span>,
    pub spec: Option<SpecPath>,
}

/// Lowered string literal binding for a contract [`Predicate`].
#[derive(Debug, Deserialize)]
pub struct LiteralBind {
    pub name: String,
    pub string_hex: String,
}

/// Raw SMT contract predicate attached to a [`ContractId`].
#[derive(Debug, Deserialize)]
pub struct Predicate {
    pub text: String,
    #[serde(with = "ne")]
    pub symbols: BTreeSet<String>,
    #[serde(default)]
    pub literals: Vec<LiteralBind>,
}

/// Go call shape of a scanned entry point for native playback.
#[derive(Clone, Debug, Deserialize)]
pub struct ScanReplay {
    pub package: String,
    /// Function or method name.
    pub func: String,
    /// The first parameter is the method receiver.
    #[serde(default)]
    pub method: bool,
    #[serde(default)]
    pub variadic: bool,
    /// Receiver first, then parameters, in declaration order.
    #[serde(default, with = "ne")]
    pub params: Vec<ReplayParam>,
    #[serde(default, with = "ne")]
    pub imports: Vec<ReplayImport>,
    /// Why playback cannot spell this call.
    #[serde(default)]
    pub skip: Option<String>,
}

/// A parameter declaration as spelled inside the scanned package.
#[derive(Clone, Debug, Deserialize)]
pub struct ReplayParam {
    #[serde(default, with = "ne")]
    pub inaccessible: Vec<String>,
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
}

/// Import needed to spell replay parameter types.
#[derive(Clone, Debug, Deserialize)]
pub struct ReplayImport {
    pub name: String,
    pub path: String,
}

/// Verification specification entry in [`Program::specs`].
#[derive(Debug, Deserialize)]
pub struct Spec {
    /// Present on scan specs. Excluded from IR hashes.
    #[serde(default)]
    pub replay: Option<ScanReplay>,
    #[serde(default)]
    pub private_inputs: BTreeMap<String, String>,
    #[serde(default)]
    pub receiver_has_unexported_fields: bool,
    #[serde(default)]
    pub opaque: Vec<String>,
    #[serde(default)]
    pub opaque_function: Vec<String>,
    #[serde(default)]
    pub contracts: BTreeMap<ContractId, Vec<Predicate>>,
    pub recursion_depth: Option<usize>,
    #[serde(default)]
    pub allow_panic: bool,
    pub id: String,
    pub harness: FuncId,
    pub expect: Expect,
    pub check_safety: bool,
    pub loop_fuel: u32,
    #[serde(with = "ne")]
    pub func_loop_fuel: BTreeMap<FuncId, u32>,
    #[serde(with = "ne")]
    pub smt_defs: Vec<RawDef>,
}

/// Expected solver verdict for a [`Spec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expect {
    Sat,
    Unsat,
    Error,
    Vacuous,
}

/// Verbatim SMT-LIB definition snippet included with a [`Spec`].
#[derive(Debug, Deserialize)]
pub struct RawDef {
    pub text: String,
}

/// Go type lowered into the IR type table.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Type {
    Int {
        bits: u16,
        signed: bool,
    },
    Bool,
    String,
    Array {
        len: u64,
        elem: TypeId,
    },
    Slice {
        elem: TypeId,
    },
    Map {
        key: TypeId,
        elem: TypeId,
    },
    Struct {
        #[serde(with = "ne")]
        fields: Vec<Field>,
    },
    Pointer {
        elem: TypeId,
        #[serde(default)]
        zero_size: bool,
    },
    Interface {
        open: bool,
        method_count: usize,
        #[serde(default)]
        inferred: bool,
        #[serde(default)]
        exceeded_limit: usize,
        #[serde(with = "ne")]
        methods: Vec<IfaceMethod>,
        #[serde(with = "ne")]
        implementors: Vec<TypeId>,
    },
    Named {
        name: String,
        underlying: TypeId,
    },
    External {
        name: String,
    },
}

/// Field declaration inside [`Type::Struct`].
#[derive(Debug, Deserialize)]
pub struct Field {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
}

/// Method signature inside [`Type::Interface`].
#[derive(Debug, Deserialize)]
pub struct IfaceMethod {
    pub index: usize,
    #[serde(with = "ne")]
    pub params: Vec<TypeId>,
    #[serde(with = "ne")]
    pub results: Vec<TypeId>,
}

/// Lowered Go function or spec harness.
#[derive(Debug, Deserialize)]
pub struct Func {
    pub contract: Option<ContractId>,
    pub name: String,
    #[serde(with = "ne")]
    pub params: Vec<LocalId>,
    #[serde(with = "ne")]
    pub results: Vec<TypeId>,
    #[serde(with = "ne")]
    pub locals: Vec<LocalDecl>,
    #[serde(with = "ne")]
    pub values: Vec<TypeId>,
    pub labels: u32,
    #[serde(with = "ne")]
    pub body: Block,
}

impl Func {
    /// Looks up the IR [`TypeId`] of an SSA [`ValueId`].
    pub fn value_ty(&self, id: ValueId) -> Result<TypeId, IrError> {
        at(&self.values, id.0, "ValueId").copied()
    }

    /// Looks up a local variable declaration by [`LocalId`].
    pub fn local(&self, id: LocalId) -> Result<&LocalDecl, IrError> {
        at(&self.locals, id.0, "LocalId")
    }

    /// Returns `true` if control can statically reach the end of [`Func::body`]
    /// without a return or terminal trap.
    pub fn falls_through(&self) -> bool {
        crate::validate::falls_through(&self.body)
    }
}

/// Local variable declaration in [`Func::locals`].
#[derive(Debug, Deserialize)]
pub struct LocalDecl {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
}

/// Sequence of IR statements.
pub type Block = Vec<Stmt>;

macro_rules! stmts {
    ($($variant:ident => $wire:literal { $($(#[$meta:meta])* $field:ident : $ty:ty),* $(,)? }),+ $(,)?) => {
        /// Structured IR statement.
        #[derive(Debug, Deserialize)]
        #[serde(tag = "kind", rename_all = "snake_case")]
        pub enum Stmt {
            $(
                $variant {
                    #[serde(flatten)]
                    origin: StmtOrigin,
                    $($(#[$meta])* $field: $ty,)*
                },
            )+
        }

        impl Stmt {
            /// Wire `kind` tag of this statement.
            pub fn name(&self) -> &'static str {
                match self {
                    $(Self::$variant { .. } => $wire,)+
                }
            }
        }
    };
}

stmts! {
    Assign => "assign" { #[serde(default)] decl_init: bool, dst: Place, src: Operand },
    Eval => "eval" {
        dst: ValueId,
        op: Op,
        #[serde(with = "ne")] args: Vec<Operand>,
        #[serde(rename = "type")] ty: TypeId,
    },
    Call => "call" {
        #[serde(with = "ne")] dsts: Vec<ValueId>,
        callee: Callee,
        #[serde(with = "ne")] args: Vec<Operand>,
    },
    Load => "load" { dst: ValueId, src: Place },
    AddrOf => "addr_of" { dst: ValueId, src: Place },
    New => "new" { dst: ValueId, #[serde(rename = "type")] ty: TypeId },
    Unwind => "unwind" { #[serde(with = "ne")] body: Block },
    If => "if" {
        cond: Operand,
        #[serde(with = "ne")] then: Block,
        #[serde(rename = "else", with = "ne")] els: Block,
    },
    Loop => "loop" {
        #[serde(with = "ne")] head: Block,
        cond: Operand,
        #[serde(with = "ne")] body: Block,
        #[serde(with = "ne")] post: Block,
    },
    Trap => "trap" { trap: TrapKind, cond: Operand, #[serde(default)] reason: Option<String> },
    Assume => "assume" { cond: Operand },
    Assert => "assert" { #[serde(default)] locals: Vec<LocalId>, cond: Operand },
    Choose => "choose" { input: Option<String>, dst: ValueId },
    Raw => "raw" {
        dst: ValueId,
        text: String,
        #[serde(with = "ne")] binds: Vec<Bind>,
    },
    Label => "label" { target: LabelId },
    Jump => "jump" { target: LabelId },
    Break => "break" {},
    Continue => "continue" {},
    Return => "return" { #[serde(with = "ne")] vals: Vec<Operand> },
}

/// Role of a symbol bound into a raw SMT expression or contract predicate.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum BindRole {
    Pre,
    Post,
    Snapshot,
    PreObserve,
    Observe,
    Literal,
    /// Synthesized by VC generation for contract `argN` bindings (never present in IR JSON).
    #[serde(skip)]
    Argument,
    /// Synthesized by VC generation for contract `resultN` bindings (never present in IR JSON).
    #[serde(skip)]
    Result,
}

/// Operand binding in [`Stmt::Raw`].
#[derive(Debug, Deserialize)]
pub struct Bind {
    pub role: BindRole,
    #[serde(default)]
    pub referenced: bool,
    pub name: String,
    pub val: Operand,
}

/// Addressable storage location in [`Stmt::Assign`], [`Stmt::Load`], and [`Stmt::AddrOf`].
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Place {
    Local { local: LocalId },
    Global { global: GlobalId },
    FieldOf { base: Box<Place>, field: u32 },
    Index { base: Box<Place>, index: Operand },
    SliceIndex { slice: Operand, index: Operand },
    Deref { ptr: Operand },
}

impl Place {
    /// Strips enclosing [`Place::FieldOf`] projections to return the base place.
    pub fn root(&self) -> &Self {
        let mut root = self;
        while let Self::FieldOf { base, .. } = root {
            root = base;
        }
        root
    }
}

/// Value operand in expressions and statements.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Operand {
    Value {
        id: ValueId,
    },
    /// Integers use decimal and Go string bytes use lowercase hex. Omitted payloads are zero.
    Const {
        #[serde(rename = "type")]
        ty: TypeId,
        int: Option<String>,
        #[serde(default)]
        bool: bool,
        #[serde(default)]
        string_hex: String,
    },
}

/// Pure expression operator in [`Stmt::Eval`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Op {
    Panicked,
    Add,
    Sub,
    Mul,
    Quo,
    Rem,
    Neg,
    And,
    Or,
    Xor,
    AndNot,
    Shl,
    Shr,
    Com,
    Not,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Convert,
    TypeIs,
    TypeAssert,
    Len,
    Cap,
    Slice,
    StrIndex,
    MapHas,
}

macro_rules! trap_kinds {
    ($($variant:ident => $wire:literal),+ $(,)?) => {
        /// Runtime safety trap kind checked by [`Stmt::Trap`].
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
        pub enum TrapKind {
            $(#[serde(rename = $wire)] $variant,)+
        }

        impl TrapKind {
            /// Wire name, matching the serde names above and Go `internal/ir`.
            pub fn as_str(self) -> &'static str {
                match self {
                    $(Self::$variant => $wire,)+
                }
            }
        }
    };
}

trap_kinds! {
    Bounds => "bounds",
    SliceBounds => "slice_bounds",
    NilDeref => "nil_deref",
    NilMapWrite => "nil_map_write",
    DivZero => "div_zero",
    Div64Overflow => "div64_overflow",
    BitsCarry => "bits_carry",
    NegativeShift => "negative_shift",
    TypeAssert => "type_assert",
    MakeBounds => "make_bounds",
    Panic => "no_panic",
    Unsupported => "unsupported",
}

impl TrapKind {
    /// Whether violating this check panics in Go.
    pub fn panics(self) -> bool {
        !matches!(self, Self::BitsCarry | Self::Unsupported)
    }
}

/// Target metadata for [`Stmt::Call`].
#[derive(Debug, Deserialize)]
pub struct Callee {
    pub contract: Option<ContractId>,
    #[serde(default)]
    pub method: Option<usize>,
    pub kind: CalleeKind,
    pub func: FuncId,
    pub iface: TypeId,
    pub name: String,
}

/// Dispatch classification for [`Callee`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CalleeKind {
    Extern,
    Func,
    Iface,
    Builtin,
    Intrinsic,
}
