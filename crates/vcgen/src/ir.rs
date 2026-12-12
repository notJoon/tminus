//! Mirror of the CheckedProgram JSON written by internal/ir.

use std::collections::BTreeMap;

use serde::{Deserialize, Deserializer};

// Go encodes nil slices and maps as null.
fn null_as_empty<'de, T, D>(deserializer: D) -> Result<T, D::Error>
where
    T: Deserialize<'de> + Default,
    D: Deserializer<'de>,
{
    Ok(Option::<T>::deserialize(deserializer)?.unwrap_or_default())
}

id!(
    FileId, TypeId, FuncId, GlobalId, LocalId, ValueId, LabelId, StmtId
);

#[derive(Debug, Deserialize)]
pub struct Program {
    pub version: u32,
    #[serde(deserialize_with = "null_as_empty")]
    pub files: Vec<File>,
    #[serde(deserialize_with = "read_types")]
    pub types: Vec<Type>,
    #[serde(deserialize_with = "null_as_empty")]
    pub funcs: Vec<Func>,
    #[serde(deserialize_with = "null_as_empty")]
    pub globals: Vec<GlobalDecl>,
    pub global_init: FuncId,
    #[serde(deserialize_with = "null_as_empty")]
    pub init_funcs: Vec<FuncId>,
    #[serde(deserialize_with = "null_as_empty")]
    pub specs: Vec<Spec>,
}

fn read_types<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<Type>, D::Error> {
    let types: Vec<Type> = null_as_empty(deserializer)?;
    for (i, ty) in types.iter().enumerate() {
        let Type::Interface { implementors, .. } = ty else {
            continue;
        };
        for (j, id) in implementors.iter().enumerate() {
            let candidate = match types.get(id.0 as usize) {
                Some(Type::Named { underlying, .. }) => types.get(underlying.0 as usize),
                other => other,
            };
            if matches!(
                candidate,
                None | Some(Type::Interface { .. } | Type::Named { .. })
            ) {
                return Err(serde::de::Error::custom(format!(
                    "types[{i}].implementors[{j}]: type {} must be concrete",
                    id.0
                )));
            }
        }
    }
    Ok(types)
}

#[derive(Debug, Deserialize)]
pub struct File {
    pub path: String,
}

#[derive(Clone, Copy, Debug, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug, Deserialize)]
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
pub struct Predicate {
    pub text: String,
    #[serde(deserialize_with = "null_as_empty")]
    pub symbols: std::collections::BTreeSet<String>,
}

#[derive(Debug, Deserialize)]
pub struct Spec {
    #[serde(default)]
    pub opaque: Vec<String>,
    #[serde(default)]
    pub opaque_function: Vec<String>,
    #[serde(default)]
    pub contracts: BTreeMap<String, Vec<Predicate>>,
    pub recursion_depth: Option<usize>,
    #[serde(default)]
    pub allow_panic: bool,
    pub id: String,
    pub description: String,
    pub harness: FuncId,
    pub expect: Expect,
    pub check_safety: bool,
    pub skip_init: bool,
    pub loop_fuel: u32,
    #[serde(deserialize_with = "null_as_empty")]
    pub func_loop_fuel: BTreeMap<FuncId, u32>,
    #[serde(deserialize_with = "null_as_empty")]
    pub smt_defs: Vec<RawDef>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expect {
    Sat,
    Unsat,
}

#[derive(Debug, Deserialize)]
pub struct RawDef {
    pub text: String,
    pub spec: SpecPath,
}

#[derive(Debug, Deserialize)]
pub struct GlobalDecl {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
    pub span: Span,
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
        #[serde(deserialize_with = "null_as_empty")]
        fields: Vec<Field>,
    },
    Pointer {
        elem: TypeId,
    },
    Interface {
        open: bool,
        #[serde(default)]
        exceeded_limit: usize,
        #[serde(deserialize_with = "null_as_empty")]
        methods: Vec<IfaceMethod>,
        #[serde(deserialize_with = "null_as_empty")]
        implementors: Vec<TypeId>,
    },
    Named {
        name: String,
        underlying: TypeId,
        #[serde(deserialize_with = "null_as_empty")]
        methods: Vec<FuncId>,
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
    pub name: String,
    #[serde(deserialize_with = "null_as_empty")]
    pub params: Vec<TypeId>,
    #[serde(deserialize_with = "null_as_empty")]
    pub results: Vec<TypeId>,
}

#[derive(Debug, Deserialize)]
pub struct Func {
    pub name: String,
    pub recv: Option<Receiver>,
    #[serde(deserialize_with = "null_as_empty")]
    pub params: Vec<LocalId>,
    #[serde(deserialize_with = "null_as_empty")]
    pub results: Vec<TypeId>,
    #[serde(deserialize_with = "null_as_empty")]
    pub locals: Vec<LocalDecl>,
    #[serde(deserialize_with = "null_as_empty")]
    pub values: Vec<TypeId>,
    pub labels: u32,
    #[serde(deserialize_with = "null_as_empty")]
    pub body: Block,
    pub span: Option<Span>,
    pub hash: Option<String>,
}

#[derive(Debug, Deserialize)]
pub struct Receiver {
    #[serde(rename = "type")]
    pub ty: TypeId,
    pub ptr: bool,
}

#[derive(Debug, Deserialize)]
pub struct LocalDecl {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: TypeId,
    pub span: Option<Span>,
}

pub type Block = Vec<Stmt>;

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Stmt {
    Assign {
        #[serde(default)]
        decl_init: bool,
        #[serde(flatten)]
        origin: Origin,
        dst: Place,
        src: Operand,
    },
    Eval {
        #[serde(flatten)]
        origin: Origin,
        dst: ValueId,
        op: Op,
        #[serde(deserialize_with = "null_as_empty")]
        args: Vec<Operand>,
        #[serde(rename = "type")]
        ty: TypeId,
    },
    Call {
        #[serde(flatten)]
        origin: Origin,
        #[serde(deserialize_with = "null_as_empty")]
        dsts: Vec<ValueId>,
        callee: Callee,
        #[serde(deserialize_with = "null_as_empty")]
        args: Vec<Operand>,
    },
    Load {
        #[serde(flatten)]
        origin: Origin,
        dst: ValueId,
        src: Place,
    },
    AddrOf {
        #[serde(flatten)]
        origin: Origin,
        dst: ValueId,
        src: Place,
    },
    New {
        #[serde(flatten)]
        origin: Origin,
        dst: ValueId,
        #[serde(rename = "type")]
        ty: TypeId,
    },
    If {
        #[serde(flatten)]
        origin: Origin,
        cond: Operand,
        #[serde(deserialize_with = "null_as_empty")]
        then: Block,
        #[serde(rename = "else")]
        #[serde(deserialize_with = "null_as_empty")]
        els: Block,
    },
    Loop {
        #[serde(flatten)]
        origin: Origin,
        #[serde(deserialize_with = "null_as_empty")]
        head: Block,
        cond: Operand,
        #[serde(deserialize_with = "null_as_empty")]
        body: Block,
        #[serde(deserialize_with = "null_as_empty")]
        post: Block,
    },
    Trap {
        #[serde(flatten)]
        origin: Origin,
        trap: TrapKind,
        cond: Operand,
    },
    Assume {
        #[serde(flatten)]
        origin: Origin,
        cond: Operand,
    },
    Assert {
        #[serde(flatten)]
        origin: Origin,
        cond: Operand,
    },
    Choose {
        #[serde(flatten)]
        origin: Origin,
        dst: ValueId,
        #[serde(default)]
        max_cap: u32,
    },
    Raw {
        #[serde(flatten)]
        origin: Origin,
        dst: ValueId,
        text: String,
        #[serde(deserialize_with = "null_as_empty")]
        binds: Vec<Bind>,
    },
    Label {
        #[serde(flatten)]
        origin: Origin,
        target: LabelId,
    },
    Jump {
        #[serde(flatten)]
        origin: Origin,
        target: LabelId,
    },
    Break {
        #[serde(flatten)]
        origin: Origin,
    },
    Continue {
        #[serde(flatten)]
        origin: Origin,
    },
    Return {
        #[serde(flatten)]
        origin: Origin,
        #[serde(deserialize_with = "null_as_empty")]
        vals: Vec<Operand>,
    },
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrapKind {
    Bounds,
    SliceBounds,
    NilDeref,
    NilMapWrite,
    DivZero,
    #[serde(rename = "div64_overflow")]
    Div64Overflow,
    BitsCarry,
    NegativeShift,
    TypeAssert,
    MakeBounds,
    #[serde(rename = "no_panic")]
    Panic,
}

impl TrapKind {
    /// Wire name, matching the serde names above and internal/ir.
    pub fn as_str(self) -> &'static str {
        match self {
            TrapKind::Bounds => "bounds",
            TrapKind::SliceBounds => "slice_bounds",
            TrapKind::NilDeref => "nil_deref",
            TrapKind::NilMapWrite => "nil_map_write",
            TrapKind::DivZero => "div_zero",
            TrapKind::Div64Overflow => "div64_overflow",
            TrapKind::BitsCarry => "bits_carry",
            TrapKind::NegativeShift => "negative_shift",
            TrapKind::TypeAssert => "type_assert",
            TrapKind::MakeBounds => "make_bounds",
            TrapKind::Panic => "no_panic",
        }
    }
}

#[derive(Debug, Deserialize)]
pub struct Callee {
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
