//! Symbolic execution state of the VC generator.

use std::collections::HashMap;

use crate::ir::{FuncId, TypeId, ValueId};
use crate::term::{SliceWindow, TermId};

id!(MapId, HasherId);

/// Symbolic value. Arrays and structs copy on assignment, everything else
/// shares storage by ID.
#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Scalar(TermId),
    Array(TermId),
    Slice(SliceHeader),
    Struct(Vec<Val>),
    /// Object ID term, 0 is nil.
    Ptr(TermId),
    /// Zero tag denotes nil. The payload identifies an immutable box.
    Iface {
        tag: TermId,
        payload: TermId,
    },
    Map(MapId),
    /// Opaque `[]byte`. `known_len` is semantic, `len` needs it after `make([]byte, n)`.
    AbsBytes {
        rank: TermId,
        known_len: Option<TermId>,
    },
    Hasher(HasherId),
}

#[derive(Clone, Debug, PartialEq)]
pub struct SliceHeader {
    /// Object index and selection condition for each possible backing array.
    pub backing: Vec<(usize, TermId)>,
    pub window: SliceWindow,
    pub cap: u64,
}

/// Per call locals, temporaries and path flags.
#[derive(Clone, Debug)]
pub struct Frame {
    pub func: FuncId,
    pub(crate) dispatch_span: Option<crate::ir::Span>,
    pub locals: Vec<Val>,
    pub addresses: HashMap<crate::ir::LocalId, usize>,
    pub values: Vec<Option<Val>>,
    /// Backing array at the point a harness SSA slice value was captured.
    pub(crate) slice_backings: HashMap<ValueId, TermId>,
    pub(crate) defined_values: Vec<ValueId>,
    pub path: TermId,
    pub returned: TermId,
    pub panicked: TermId,
    pub broke: TermId,
    pub continued: TermId,
    /// Path condition of pending forward jumps, by LabelId.
    pub jumped: Vec<Option<TermId>>,
    pub results: Vec<Val>,
}

impl Frame {
    pub(crate) fn clear_values_since(&mut self, mark: usize) {
        for id in self.defined_values.drain(mark..) {
            self.values[id.0 as usize] = None;
            self.slice_backings.remove(&id);
        }
    }
}

/// Heap tables. IDs are only appended, so sibling branches never reuse one.
#[derive(Clone, Debug, Default)]
pub struct Storage {
    pub objects: Vec<Object>,
    pub(crate) field_objects: HashMap<(usize, usize), usize>,
    pub buffers: Vec<Buffer>,
    pub maps: Vec<MapState>,
    pub hashers: Vec<HasherState>,
}

/// Heap object. Its type tag derives from `ty`.
#[derive(Clone, Debug)]
pub struct Object {
    pub ty: TypeId,
    pub data: ObjectData,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ObjectData {
    Owned(Val),
    Field { parent: usize, index: usize },
}

#[derive(Clone, Debug)]
pub struct Buffer {
    pub elem: TypeId,
    pub max_cap: u32,
    pub elems: Elems,
}

#[derive(Clone, Debug)]
pub enum Elems {
    /// One term per slot for small buffers.
    Scalar(Vec<TermId>),
    /// SMT array term.
    Array(TermId),
}

#[derive(Clone, Debug)]
pub struct MapState {
    pub key: TypeId,
    pub elem: TypeId,
    pub vals: TermId,
    pub has: TermId,
    pub is_nil: TermId,
}

/// Streaming sha256 input, one variant per path.
#[derive(Clone, Debug)]
pub struct HasherState {
    pub variants: Vec<(TermId, Vec<HashChunk>)>,
}

/// Canonical sha256 input chunk, so equal bytes give equal digest terms.
#[derive(Clone, Debug)]
pub enum HashChunk {
    Byte(TermId),
    B32(TermId),
    Uvarint { val: TermId, len: TermId },
    AbsBytes { rank: TermId, len: TermId },
}
