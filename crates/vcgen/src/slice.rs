//! Slice headers refer to live storage. Harness bindings capture an immutable array.

use std::collections::BTreeMap;

use tminus_ir::term::{TermId, TermOp, Ty};

use crate::VcError;
use crate::state::{Storage, Val};
use crate::term::{FALSE, GO_INT, TRUE, Terms};

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct SliceHeader {
    // Object index and selection condition for each possible backing array.
    backing: Vec<(usize, TermId)>,
    offset: TermId,
    pub len: TermId,
    pub cap: TermId,
}

impl SliceHeader {
    pub fn nil(terms: &mut Terms) -> Self {
        let zero = terms.int_lit(0.into(), GO_INT);
        Self {
            backing: vec![],
            offset: zero,
            len: zero,
            cap: zero,
        }
    }

    pub fn new(terms: &mut Terms, backing: Vec<(usize, TermId)>, len: TermId, cap: TermId) -> Self {
        Self::with_offset(backing, terms.int_lit(0.into(), GO_INT), len, cap)
    }

    pub fn with_offset(
        backing: Vec<(usize, TermId)>,
        offset: TermId,
        len: TermId,
        cap: TermId,
    ) -> Self {
        Self {
            backing,
            offset,
            len,
            cap,
        }
    }

    /// Candidate backings and window offset, for replay.
    pub fn parts(&self) -> (&[(usize, TermId)], TermId) {
        (&self.backing, self.offset)
    }

    // Bounds are checked by the preceding traps. Preserve the backing beyond hi.
    pub fn reslice(self, terms: &mut Terms, lo: TermId, hi: TermId) -> Self {
        Self {
            backing: self.backing,
            offset: terms.fold_op(TermOp::Add, GO_INT, vec![self.offset, lo]),
            len: terms.fold_op(TermOp::Sub, GO_INT, vec![hi, lo]),
            cap: terms.fold_op(TermOp::Sub, GO_INT, vec![self.cap, lo]),
        }
    }

    pub fn mux(terms: &mut Terms, c: TermId, y: &Self, n: &Self) -> Self {
        if c == TRUE || y == n {
            return y.clone();
        }
        if c == FALSE {
            return n.clone();
        }
        let mut backing = BTreeMap::new();
        for (header, path) in [(y, c), (n, terms.not(c))] {
            header.merge_backings(terms, path, &mut backing);
        }
        Self {
            backing: backing.into_iter().collect(),
            offset: terms.ite(c, y.offset, n.offset),
            len: terms.ite(c, y.len, n.len),
            cap: terms.ite(c, y.cap, n.cap),
        }
    }

    pub fn merge_backings(
        &self,
        terms: &mut Terms,
        path: TermId,
        into: &mut BTreeMap<usize, TermId>,
    ) {
        for &(id, selected) in &self.backing {
            let guard = terms.and(path, selected);
            let entry = into.entry(id).or_insert(FALSE);
            *entry = terms.or(*entry, guard);
        }
    }

    /// A caller holding this header can extend a window up to capacity, starting at or after its offset.
    pub fn contains_window(&self, terms: &mut Terms, start: TermId, end: TermId) -> TermId {
        let limit = terms.fold_op(TermOp::Add, Ty::MathInt, vec![self.offset, self.cap]);
        let starts_inside = terms.le(self.offset, start);
        let ends_inside = terms.le(end, limit);
        terms.and(starts_inside, ends_inside)
    }

    pub fn snapshot(
        &self,
        terms: &mut Terms,
        storage: &Storage,
        empty: TermId,
    ) -> Result<TermId, VcError> {
        self.backing
            .iter()
            .try_fold(empty, |other, &(id, selected)| {
                Ok(terms.ite(selected, storage.backing_array(id)?, other))
            })
    }

    pub fn view(&self, terms: &mut Terms, backing: TermId, empty: TermId) -> TermId {
        let non_nil = self
            .backing
            .iter()
            .fold(FALSE, |acc, &(_, selected)| terms.or(acc, selected));
        terms.intern(
            TermOp::SliceView,
            terms.ty(empty).clone(),
            [backing, empty, self.offset, self.len, non_nil],
        )
    }

    pub fn read(
        &self,
        terms: &mut Terms,
        storage: &Storage,
        index: TermId,
        zero: TermId,
    ) -> Result<TermId, VcError> {
        let idx = terms.fold_op(TermOp::Add, Ty::MathInt, vec![self.offset, index]);
        self.backing
            .iter()
            .try_fold(zero, |other, &(id, selected)| {
                let value = terms.select(storage.backing_array(id)?, idx)?;
                Ok(terms.ite(selected, value, other))
            })
    }

    pub fn write(
        &self,
        terms: &mut Terms,
        storage: &mut Storage,
        index: TermId,
        value: TermId,
    ) -> Result<(), VcError> {
        let idx = terms.fold_op(TermOp::Add, Ty::MathInt, vec![self.offset, index]);
        self.update(terms, storage, TRUE, |terms, old| {
            terms.store(old, idx, value)
        })
    }

    pub fn copy_from(
        &self,
        terms: &mut Terms,
        storage: &mut Storage,
        src: &Self,
        active: TermId,
    ) -> Result<TermId, VcError> {
        let shorter = terms.lt(src.len, self.len);
        let count = terms.ite(shorter, src.len, self.len);
        // Capture the source before writing an overlapping destination.
        if let Some(&(id, _)) = src.backing.first() {
            let source = src.snapshot(terms, storage, storage.backing_array(id)?)?;
            self.update(terms, storage, active, |terms, old| {
                Ok(terms.intern(
                    TermOp::SliceCopy,
                    terms.ty(old).clone(),
                    [source, old, src.offset, self.offset, count],
                ))
            })?;
        }
        Ok(count)
    }

    fn update(
        &self,
        terms: &mut Terms,
        storage: &mut Storage,
        active: TermId,
        transform: impl Fn(&mut Terms, TermId) -> Result<TermId, VcError>,
    ) -> Result<(), VcError> {
        for &(id, selected) in &self.backing {
            let old = storage.backing_array(id)?;
            let updated = transform(terms, old)?;
            let guard = terms.and(selected, active);
            *storage.value_mut(id)? = Val::Array(terms.ite(guard, updated, old));
        }
        Ok(())
    }
}
