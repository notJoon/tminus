//! Mirror of the CheckedProgram JSON written by internal/ir.

use std::collections::{BTreeMap, BTreeSet};

use serde::Deserialize;

use crate::term::Ty;
use crate::{VcError, at};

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
    ContractId, FileId, TypeId, FuncId, GlobalId, LocalId, ValueId, LabelId, StmtId
);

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
    #[serde(with = "ne")]
    pub globals: Vec<serde::de::IgnoredAny>,
    pub global_init: FuncId,
    #[serde(with = "ne")]
    pub init_funcs: Vec<FuncId>,
    #[serde(with = "ne")]
    pub specs: Vec<Spec>,
}

impl Program {
    pub(crate) fn ty(&self, id: TypeId) -> Result<&Type, VcError> {
        at(&self.types, id.0, "TypeId")
    }

    /// Unwraps a `Type::Named` wrapper to its concrete or interface representation.
    pub fn underlying(&self, id: TypeId) -> Result<&Type, VcError> {
        match self.ty(id)? {
            Type::Named { underlying, .. } => self.ty(*underlying),
            ty => Ok(ty),
        }
    }

    pub(crate) fn func(&self, id: FuncId) -> Result<&Func, VcError> {
        at(&self.funcs, id.0, "FuncId")
    }

    pub(crate) fn contract_name(&self, id: ContractId) -> Result<&str, VcError> {
        at(&self.contract_targets, id.0, "ContractId").map(String::as_str)
    }

    /// Human-readable Go type name for diagnostics and closed-interface reports.
    pub(crate) fn type_label(&self, id: TypeId) -> String {
        if let Some(label) = self.type_labels.get(&id) {
            return label.clone();
        }
        match self.types.get(id.0 as usize) {
            Some(Type::Named { name, .. }) => name.clone(),
            _ => format!("type#{}", id.0),
        }
    }

    /// Lowers a scalar or 1D scalar-array IR type into its symbolic `term::Ty`.
    pub(crate) fn term_ty(&self, id: TypeId) -> Result<Ty, VcError> {
        match self.underlying(id)? {
            Type::Array { elem, .. } => {
                let element = self.underlying(*elem)?;
                if matches!(element, Type::Array { .. } | Type::External { .. }) {
                    return unsupported!("array element {element:?}");
                }
                Ok(Ty::Array {
                    index: Box::new(Ty::MathInt),
                    elem: Box::new(self.term_ty(*elem)?),
                })
            }
            source => scalar_ty(source, id),
        }
    }
}

pub(crate) fn scalar_ty(source: &Type, id: TypeId) -> Result<Ty, VcError> {
    match source {
        Type::Int { bits, signed } => Ok(Ty::Int {
            bits: *bits,
            signed: *signed,
        }),
        Type::External { name } if name == "func" => Ok(Ty::Sort(format!("Func_{}", id.0))),
        Type::External { .. } => Ok(Ty::Sort(format!("Ext_{}", id.0))),
        Type::String => Ok(Ty::Str),
        Type::Bool => Ok(Ty::Bool),
        other => unsupported!("type {other:?}"),
    }
}

#[derive(Debug, Deserialize)]
pub struct File {
    pub path: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Deserialize)]
pub struct SpecPath {
    pub spec: String,
    pub field: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Origin {
    pub stmt: StmtId,
    pub span: Option<Span>,
    pub spec: Option<SpecPath>,
}

#[derive(Debug, Deserialize)]
pub struct LiteralBind {
    pub name: String,
    pub string_hex: String,
}

#[derive(Debug, Deserialize)]
pub struct Predicate {
    pub text: String,
    #[serde(with = "ne")]
    pub symbols: BTreeSet<String>,
    #[serde(default)]
    pub literals: Vec<LiteralBind>,
}

#[derive(Debug, Deserialize)]
pub struct Spec {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expect {
    Sat,
    Unsat,
    Error,
    Vacuous,
}

#[derive(Debug, Deserialize)]
pub struct RawDef {
    pub text: String,
}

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

#[derive(Debug, Deserialize)]
pub struct Field {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
}

#[derive(Debug, Deserialize)]
pub struct IfaceMethod {
    pub index: usize,
    #[serde(with = "ne")]
    pub params: Vec<TypeId>,
    #[serde(with = "ne")]
    pub results: Vec<TypeId>,
}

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
    pub(crate) fn value_ty(&self, id: ValueId) -> Result<TypeId, VcError> {
        at(&self.values, id.0, "ValueId").copied()
    }

    pub(crate) fn local(&self, id: LocalId) -> Result<&LocalDecl, VcError> {
        at(&self.locals, id.0, "LocalId")
    }
}

#[derive(Debug, Deserialize)]
pub struct LocalDecl {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
}

pub type Block = Vec<Stmt>;

macro_rules! stmts {
    ($($variant:ident => $wire:literal { $($(#[$meta:meta])* $field:ident : $ty:ty),* $(,)? }),+ $(,)?) => {
        #[derive(Debug, Deserialize)]
        #[serde(tag = "kind", rename_all = "snake_case")]
        pub enum Stmt {
            $(
                $variant {
                    #[serde(flatten)]
                    origin: Origin,
                    $($(#[$meta])* $field: $ty,)*
                },
            )+
        }

        impl Stmt {
            /// Wire `kind` tag of this statement.
            pub(crate) fn name(&self) -> &'static str {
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
    Trap => "trap" { trap: TrapKind, cond: Operand },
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

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum BindRole {
    Pre,
    Post,
    Snapshot,
    PreObserve,
    Observe,
    Literal,
    #[serde(skip)]
    Argument,
    #[serde(skip)]
    Result,
}

#[derive(Debug, Deserialize)]
pub struct Bind {
    pub role: BindRole,
    #[serde(default)]
    pub referenced: bool,
    pub name: String,
    pub val: Operand,
}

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
    pub fn root(&self) -> &Self {
        let mut root = self;
        while let Self::FieldOf { base, .. } = root {
            root = base;
        }
        root
    }
}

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
    MapHas,
}

macro_rules! trap_kinds {
    ($($variant:ident => $wire:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
        pub enum TrapKind {
            $(#[serde(rename = $wire)] $variant,)+
        }

        impl TrapKind {
            /// Wire name, matching the serde names above and internal/ir.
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
}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CalleeKind {
    Extern,
    Func,
    Iface,
    Builtin,
    Intrinsic,
}
