//! Symbolic execution state: values, call frames, and heap storage.

use std::collections::HashMap;

use tminus_ir::Origin;
use tminus_ir::ir::{
    Func, FuncId, LocalId, Place, Program, Span, Stmt, StmtOrigin, Type, TypeId, ValueId,
};
use tminus_ir::term::TermId;

use crate::slice::SliceHeader;
use crate::term::{FALSE, Terms};
use crate::{VcError, at, at_mut};

/// Symbolic value. Arrays and structs copy on assignment; pointers and interfaces share by ID.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Val {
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
}

impl Val {
    /// Selects between `y` and `n` under branch condition `c`.
    pub fn mux(terms: &mut Terms, c: TermId, y: &Self, n: &Self) -> Result<Self, VcError> {
        Ok(match (y, n) {
            (Self::Iface { tag: a, payload: b }, Self::Iface { tag: x, payload: z }) => {
                Self::Iface {
                    tag: terms.ite(c, *a, *x),
                    payload: terms.ite(c, *b, *z),
                }
            }
            (Self::Scalar(y), Self::Scalar(n)) => Self::Scalar(terms.ite(c, *y, *n)),
            (Self::Ptr(y), Self::Ptr(n)) => Self::Ptr(terms.ite(c, *y, *n)),
            (Self::Array(y), Self::Array(n)) => Self::Array(terms.ite(c, *y, *n)),
            (Self::Struct(y), Self::Struct(n)) if y.len() == n.len() => Self::Struct(
                y.iter()
                    .zip(n)
                    .map(|(a, b)| Self::mux(terms, c, a, b))
                    .collect::<Result<_, _>>()?,
            ),
            (Self::Slice(y), Self::Slice(n)) => Self::Slice(SliceHeader::mux(terms, c, y, n)),
            _ => return unsupported!("branch value type"),
        })
    }
}

/// Per-call locals, temporaries, and path flags.
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    pub func: FuncId,
    pub dispatch_span: Option<Span>,
    pub locals: Vec<Val>,
    pub addresses: HashMap<LocalId, usize>,
    /// SSA values, each with the frozen backing array captured when a harness value holds a slice.
    values: Vec<Option<(Val, Option<TermId>)>>,
    pub defined_values: Vec<ValueId>,
    pub path: TermId,
    pub returned: TermId,
    pub panicked: TermId,
    pub unsupported: TermId,
    pub exhausted: TermId,
    pub broke: TermId,
    pub continued: TermId,
    /// Path condition of pending forward jumps, by LabelId.
    pub jumped: Vec<Option<TermId>>,
    pub results: Vec<Val>,
}

impl Frame {
    /// Builds a call frame and pre-allocates heap slots for address-taken locals.
    pub fn new(
        func_id: FuncId,
        func: &Func,
        locals: Vec<Val>,
        path: TermId,
        dispatch_span: Option<Span>,
        storage: &mut Storage,
    ) -> Result<Self, VcError> {
        let mut addresses = HashMap::new();
        allocate_locals(&func.body, &locals, func, &mut addresses, storage)?;
        Ok(Self {
            func: func_id,
            dispatch_span,
            locals,
            addresses,
            values: vec![None; func.values.len()],
            defined_values: Vec::new(),
            path,
            returned: FALSE,
            panicked: FALSE,
            unsupported: FALSE,
            exhausted: FALSE,
            broke: FALSE,
            continued: FALSE,
            jumped: vec![None; func.labels as usize],
            results: Vec::new(),
        })
    }

    /// Path condition for executions that can reach the current statement.
    pub fn active(&self, terms: &mut Terms) -> TermId {
        let mut stopped = terms.or(self.returned, self.panicked);
        stopped = terms.or(stopped, self.exhausted);
        stopped = terms.or(stopped, self.unsupported);
        stopped = terms.or(stopped, self.broke);
        stopped = terms.or(stopped, self.continued);
        for &jump in self.jumped.iter().flatten() {
            stopped = terms.or(stopped, jump);
        }
        let live = terms.not(stopped);
        terms.and(self.path, live)
    }

    /// Both fallthrough and an explicit return complete the call, unless unwinding failed.
    pub fn normal_exit(&self, terms: &mut Terms) -> TermId {
        let failed = terms.or(self.panicked, self.exhausted);
        let failed = terms.or(failed, self.unsupported);
        let normal = terms.not(failed);
        terms.and(self.path, normal)
    }

    pub fn to_origin(&self, o: &StmtOrigin) -> Origin {
        Origin {
            func: self.func,
            stmt: o.stmt,
            span: self.dispatch_span.or(o.span),
            spec: o.spec.clone(),
        }
    }

    pub fn value(&self, id: ValueId) -> Result<&Val, VcError> {
        Ok(&self.slot(id)?.0)
    }

    pub fn slice_snapshot(&self, id: ValueId) -> Result<(&SliceHeader, TermId), VcError> {
        match self.slot(id)? {
            (Val::Slice(header), Some(backing)) => Ok((header, *backing)),
            _ => invalid_ir!("missing slice snapshot"),
        }
    }

    fn slot(&self, id: ValueId) -> Result<&(Val, Option<TermId>), VcError> {
        match at(&self.values, id.0, "ValueId")? {
            Some(slot) => Ok(slot),
            None => invalid_ir!("ValueId {} used before definition", id.0),
        }
    }

    pub fn define(
        &mut self,
        id: ValueId,
        value: Val,
        slice_snapshot: Option<TermId>,
    ) -> Result<(), VcError> {
        let slot = at_mut(&mut self.values, id.0, "ValueId")?;
        if slot.is_some() {
            return invalid_ir!("ValueId {} defined more than once", id.0);
        }
        *slot = Some((value, slice_snapshot));
        self.defined_values.push(id);
        Ok(())
    }

    pub fn clear_values_since(&mut self, mark: usize) {
        for id in self.defined_values.drain(mark..) {
            self.values[id.index()] = None;
        }
    }

    /// Merges `then`-branch frame `yes` into `else`-branch `self` under condition `c`.
    pub fn merge(&mut self, yes: Self, c: TermId, terms: &mut Terms) -> Result<(), VcError> {
        for (y, n) in yes.locals.iter().zip(&mut self.locals) {
            *n = Val::mux(terms, c, y, n)?;
        }
        for (y, n) in yes.values.into_iter().zip(&mut self.values) {
            *n = match (y, n.take()) {
                (Some((y, yb)), Some((v, nb))) => {
                    let backing = match (yb, nb) {
                        (Some(yb), Some(nb)) => Some(terms.ite(c, yb, nb)),
                        (None, None) => None,
                        _ => return invalid_ir!("inconsistent slice snapshot across branches"),
                    };
                    Some((Val::mux(terms, c, &y, &v)?, backing))
                }
                _ => None,
            };
        }
        if self.results.is_empty() {
            self.results = yes.results;
        } else {
            for (y, n) in yes.results.iter().zip(&mut self.results) {
                *n = Val::mux(terms, c, y, n)?;
            }
        }
        self.panicked = terms.ite(c, yes.panicked, self.panicked);
        self.unsupported = terms.ite(c, yes.unsupported, self.unsupported);
        self.exhausted = terms.ite(c, yes.exhausted, self.exhausted);
        self.returned = terms.ite(c, yes.returned, self.returned);
        self.broke = terms.ite(c, yes.broke, self.broke);
        self.continued = terms.ite(c, yes.continued, self.continued);
        for (y, n) in yes.jumped.into_iter().zip(&mut self.jumped) {
            if y.is_some() || n.is_some() {
                *n = Some(terms.ite(c, y.unwrap_or(FALSE), n.unwrap_or(FALSE)));
            }
        }
        Ok(())
    }
}

fn allocate_locals(
    block: &[Stmt],
    locals: &[Val],
    func: &Func,
    addresses: &mut HashMap<LocalId, usize>,
    storage: &mut Storage,
) -> Result<(), VcError> {
    for stmt in block {
        match stmt {
            Stmt::AddrOf { src, .. } => {
                if let Place::Local { local } = src.root() {
                    let value = at(locals, local.0, "local")?;
                    addresses.entry(*local).or_insert_with(|| {
                        storage.alloc(func.locals[local.index()].ty, value.clone())
                    });
                }
            }
            Stmt::Unwind { body, .. } => allocate_locals(body, locals, func, addresses, storage)?,
            Stmt::If { then, els, .. } => {
                allocate_locals(then, locals, func, addresses, storage)?;
                allocate_locals(els, locals, func, addresses, storage)?;
            }
            Stmt::Loop {
                head, body, post, ..
            } => {
                for b in [head, body, post] {
                    allocate_locals(b, locals, func, addresses, storage)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Heap table. Object IDs are 1-based (`index + 1`, with 0 denoting nil) and append-only.
#[derive(Clone, Debug, Default)]
pub(crate) struct Storage {
    pub objects: Vec<Object>,
    field_objects: HashMap<(usize, usize), usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct Object {
    pub input: bool,
    /// Allocation extent for a slice-only backing object, in elements.
    pub backing_capacity: Option<TermId>,
    pub ty: TypeId,
    pub data: ObjectData,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ObjectData {
    Owned(Val),
    Field { parent: usize, index: usize },
}

impl Storage {
    pub fn alloc(&mut self, ty: TypeId, val: Val) -> usize {
        self.objects.push(Object {
            ty,
            input: false,
            backing_capacity: None,
            data: ObjectData::Owned(val),
        });
        self.objects.len() - 1
    }

    pub fn alloc_backing(
        &mut self,
        elem_ty: TypeId,
        val: Val,
        capacity: TermId,
        input: bool,
    ) -> usize {
        self.objects.push(Object {
            ty: elem_ty,
            input,
            backing_capacity: Some(capacity),
            data: ObjectData::Owned(val),
        });
        self.objects.len() - 1
    }

    /// Returns a stable heap object ID for an addressed struct field `(parent, field)`.
    pub fn field_object(
        &mut self,
        program: &Program,
        parent: usize,
        field: u32,
    ) -> Result<usize, VcError> {
        let pair = (parent, field as usize);
        if let Some(&id) = self.field_objects.get(&pair) {
            return Ok(id);
        }
        let Type::Struct { fields } = program.underlying(self.objects[parent].ty)? else {
            return invalid_ir!("expected struct address");
        };
        let ty = at(fields, field, "field")?.ty;
        self.objects.push(Object {
            ty,
            input: false,
            backing_capacity: None,
            data: ObjectData::Field {
                parent,
                index: field as usize,
            },
        });
        let id = self.objects.len() - 1;
        self.field_objects.insert(pair, id);
        Ok(id)
    }

    pub fn value(&self, i: usize) -> Result<&Val, VcError> {
        match &self.objects[i].data {
            ObjectData::Owned(v) => Ok(v),
            ObjectData::Field { parent, index } => match self.value(*parent)? {
                Val::Struct(fs) => Ok(&fs[*index]),
                _ => invalid_ir!("expected struct object"),
            },
        }
    }

    pub fn value_mut(&mut self, i: usize) -> Result<&mut Val, VcError> {
        if let ObjectData::Field { parent, index } = self.objects[i].data {
            return match self.value_mut(parent)? {
                Val::Struct(fs) => Ok(&mut fs[index]),
                _ => invalid_ir!("expected struct object"),
            };
        }
        let ObjectData::Owned(v) = &mut self.objects[i].data else {
            unreachable!()
        };
        Ok(v)
    }

    pub fn backing_array(&self, i: usize) -> Result<TermId, VcError> {
        match self.value(i)? {
            Val::Array(arr) => Ok(*arr),
            _ => invalid_ir!("slice backing must be array"),
        }
    }

    /// Merges pre-existing `Owned` heap objects modified across an `If` branch while keeping newly allocated IDs.
    pub fn merge_objects(
        &mut self,
        then_objects: &[Object],
        c: TermId,
        terms: &mut Terms,
    ) -> Result<(), VcError> {
        for (i, obj) in then_objects.iter().enumerate() {
            if let ObjectData::Owned(yes) = &obj.data {
                let merged = Val::mux(terms, c, yes, self.value(i)?)?;
                self.objects[i].data = ObjectData::Owned(merged);
            }
        }
        Ok(())
    }
}
