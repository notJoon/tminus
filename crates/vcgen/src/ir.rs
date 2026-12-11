//! Mirror of the CheckedProgram JSON written by internal/ir.

use std::collections::BTreeMap;

use serde::Deserialize;

id!(
    FileId, TypeId, FuncId, GlobalId, LocalId, ValueId, LabelId, StmtId
);

#[derive(Debug, Deserialize)]
pub struct Program {
    pub version: u32,
    pub files: Vec<File>,
    pub types: Vec<Type>,
    pub funcs: Vec<Func>,
    pub globals: Vec<GlobalDecl>,
    pub global_init: FuncId,
    pub init_funcs: Vec<FuncId>,
    pub harnesses: Vec<Harness>,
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
}

#[derive(Clone, Debug, Deserialize)]
pub struct SpecPath {
    pub spec: String,
    pub field: String,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Origin {
    pub stmt: StmtId,
    #[serde(default)]
    pub span: Option<Span>,
    #[serde(default)]
    pub spec: Option<SpecPath>,
}

#[derive(Debug, Deserialize)]
pub struct Harness {
    pub spec: String,
    pub description: String,
    pub func: FuncId,
    pub expect: Expect,
    pub check_safety: bool,
    pub skip_init: bool,
    pub loop_fuel: u32,
    pub func_loop_fuel: BTreeMap<FuncId, u32>,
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
        fields: Vec<Field>,
    },
    Pointer {
        elem: TypeId,
    },
    Interface {
        methods: Vec<IfaceMethod>,
        implementors: Vec<TypeId>,
    },
    Named {
        name: String,
        underlying: TypeId,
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
    pub name: String,
    pub params: Vec<TypeId>,
    pub results: Vec<TypeId>,
}

#[derive(Debug, Deserialize)]
pub struct Func {
    pub name: String,
    #[serde(default)]
    pub recv: Option<Receiver>,
    pub params: Vec<LocalId>,
    pub results: Vec<TypeId>,
    pub locals: Vec<LocalDecl>,
    pub values: Vec<TypeId>,
    pub labels: u32,
    pub body: Block,
    #[serde(default)]
    pub span: Option<Span>,
    #[serde(default)]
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
    #[serde(default)]
    pub span: Option<Span>,
}

pub type Block = Vec<Stmt>;

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Stmt {
    Assign {
        origin: Origin,
        dst: Place,
        src: Operand,
    },
    Eval {
        origin: Origin,
        dst: ValueId,
        op: Op,
        args: Vec<Operand>,
        #[serde(rename = "type")]
        ty: TypeId,
    },
    Call {
        origin: Origin,
        dsts: Vec<ValueId>,
        callee: Callee,
        args: Vec<Operand>,
    },
    Load {
        origin: Origin,
        dst: ValueId,
        src: Place,
    },
    AddrOf {
        origin: Origin,
        dst: ValueId,
        src: Place,
    },
    New {
        origin: Origin,
        dst: ValueId,
        #[serde(rename = "type")]
        ty: TypeId,
    },
    If {
        origin: Origin,
        cond: Operand,
        then: Block,
        #[serde(rename = "else")]
        els: Block,
    },
    Loop {
        origin: Origin,
        head: Block,
        cond: Operand,
        body: Block,
        post: Block,
    },
    Trap {
        origin: Origin,
        trap: TrapKind,
        cond: Operand,
    },
    Assume {
        origin: Origin,
        cond: Operand,
    },
    Assert {
        origin: Origin,
        cond: Operand,
    },
    Choose {
        origin: Origin,
        dst: ValueId,
        #[serde(default)]
        max_cap: u32,
    },
    Raw {
        origin: Origin,
        dst: ValueId,
        text: String,
        binds: Vec<Bind>,
    },
    Label {
        origin: Origin,
        target: LabelId,
    },
    Jump {
        origin: Origin,
        target: LabelId,
    },
    Break {
        origin: Origin,
    },
    Continue {
        origin: Origin,
    },
    Return {
        origin: Origin,
        vals: Vec<Operand>,
    },
}

#[derive(Debug, Deserialize)]
pub struct Bind {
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

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Operand {
    Value {
        id: ValueId,
    },
    /// `int` is a decimal string. Other types without `int` or `bool` are zero values.
    Const {
        #[serde(rename = "type")]
        ty: TypeId,
        #[serde(default)]
        int: Option<String>,
        #[serde(default)]
        bool: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Op {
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

#[derive(Debug, Deserialize)]
pub struct Callee {
    pub kind: CalleeKind,
    pub func: FuncId,
    pub iface: TypeId,
    pub name: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CalleeKind {
    Func,
    Iface,
    Builtin,
    Intrinsic,
}
