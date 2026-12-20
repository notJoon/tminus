//! Symbolic value synthesis, interface boxing, struct snapshots, and witness recording.

use std::collections::{BTreeMap, HashMap, HashSet};

use num_bigint::BigInt;
use tminus_ir::ir::{ContractId, File, LocalDecl, Operand, Program, Span, SpecPath, Type, TypeId};
use tminus_ir::term::{TermId, TermOp, Ty, int_range};
use tminus_ir::{
    Assumption, CallAssumption, CallAssumptionKind, CallTarget, ContractWitness, ModelValue,
    Origin, ReplayBacking, ReplayInput, ReplayObject, ReplayScalar, ReplayShape, WitnessScope,
};

use crate::exec::Executor;
use crate::slice::SliceHeader;
use crate::state::{Frame, Val};
use crate::term::{FALSE, GO_INT, TRUE};
use crate::{VcError, scalar_ty, term_ty};

/// Source/call attribution carried into symbolic value and deferred interface payload synthesis.
#[derive(Clone)]
pub(crate) struct CreationContext<'a> {
    pub origin: Origin,
    pub call: Option<(CallAssumptionKind, &'a str)>,
}

/// Role of a synthesized symbolic value, governing pointer, slice, and uninterpreted-result rules.
pub(crate) enum Choice<'b> {
    Declaration,
    Input {
        allow_pointer: bool,
        path: &'b str,
    },
    Payload,
    Component,
    AbstractResult,
    FunctionResult {
        symbol: String,
        inputs: &'b [TermId],
    },
}

/// Boxed interface payload slot; symbolic boxes set `creation` to materialize per-type payloads on demand.
pub(crate) struct IfaceBox<'a> {
    pub values: HashMap<TypeId, Val>,
    pub creation: Option<CreationContext<'a>>,
    pub witness: Option<(String, TermId)>,
}

/// Interface boxing table and tag/unbox memoization caches.
#[derive(Default)]
pub(crate) struct InterfaceStore<'a> {
    pub boxes: Vec<IfaceBox<'a>>,
    pub tag_cache: HashMap<(TermId, TypeId), TermId>,
    pub unbox_cache: HashMap<(TermId, TypeId), Val>,
}

/// Deduplicated witness, contract-application, and call-assumption collector.
#[derive(Default)]
pub(crate) struct ReportSink<'a> {
    pub private_inputs: tminus_ir::PrivateInputChoices,
    pub applied_contracts: BTreeMap<ContractId, Vec<ContractWitness>>,
    pub model_values: Vec<ModelValue>,
    pub replay_inputs: Vec<ReplayInput<TermId>>,
    /// The first input without a replay shape disables playback for the spec.
    pub replay_error: Option<String>,
    pub call_assumptions: Vec<CallAssumption>,
    seen_assumptions: HashSet<(String, CallAssumptionKind, &'a str, Option<&'a str>)>,
    seen_implementors: HashSet<(TypeId, Option<Span>, Option<SpecPath>)>,
}

impl<'a> ReportSink<'a> {
    pub fn record_call_assumption(
        &mut self,
        files: &[File],
        site: &Origin,
        kind: CallAssumptionKind,
        (name, contract): (&'a str, Option<ContractId>),
        predicate: Option<&'a str>,
    ) {
        let loc = site.location(files);
        if self.seen_assumptions.insert((loc, kind, name, predicate)) {
            self.call_assumptions.push(CallAssumption {
                kind,
                target: match contract {
                    Some(id) => CallTarget::Contract(id),
                    None => CallTarget::Named(name.into()),
                },
                origin: site.clone(),
                predicate: predicate.map(String::from),
            });
        }
    }

    /// A closed interface's candidate list is a premise of the verdict, so report it once per site.
    pub fn record_implementors(
        &mut self,
        program: &Program,
        ty: TypeId,
        site: &Origin,
    ) -> Result<(), VcError> {
        let Type::Interface {
            open: false,
            inferred,
            implementors,
            ..
        } = program.underlying(ty)?
        else {
            return Ok(());
        };

        if !self
            .seen_implementors
            .insert((ty, site.span, site.spec.clone()))
        {
            return Ok(());
        }

        let candidates: Vec<_> = implementors
            .iter()
            .map(|&id| program.type_label(id))
            .collect();
        self.call_assumptions.push(CallAssumption {
            kind: if *inferred {
                CallAssumptionKind::InferredImplementors
            } else {
                CallAssumptionKind::Implementors
            },
            target: CallTarget::Named(program.type_label(ty)),
            origin: site.clone(),
            predicate: Some(candidates.join(", ")),
        });
        Ok(())
    }
}

/// Bounds recursion through pointer types.
const REPLAY_DEPTH: usize = 32;

/// Field path of the first pointer below the top level of a payload type, e.g. `Holder.P`.
/// The heap model has no symbolic object for it, so defaulting it to nil would be unsound.
fn nested_pointer_path(program: &Program, id: TypeId) -> Result<Option<String>, VcError> {
    fn walk(program: &Program, id: TypeId, path: &str) -> Result<Option<String>, VcError> {
        match program.underlying(id)? {
            Type::Pointer { .. } => Ok(Some(path.to_owned())),
            Type::Struct { fields } => {
                for f in fields {
                    if let Some(p) = walk(program, f.ty, &format!("{path}.{}", f.name))? {
                        return Ok(Some(p));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }
    let elem = match program.underlying(id)? {
        Type::Pointer { elem, .. } => *elem,
        _ => id,
    };
    walk(program, elem, &program.type_label(elem))
}

impl<'a> Executor<'a> {
    /// Synthesizes a symbolic value for `id`, attributing unsupported types to `ctx.call` when present.
    pub(crate) fn choose_val(
        &mut self,
        id: TypeId,
        choice: Choice<'_>,
        ctx: &CreationContext<'a>,
    ) -> Result<Val, VcError> {
        let value = match choice {
            Choice::FunctionResult { symbol, inputs } => {
                self.function_result(id, &ctx.origin, &symbol, inputs)
            }
            _ => self.fresh_val(id, choice, ctx),
        };
        match (value, ctx.call) {
            (Err(VcError::Unsupported(reason)), Some((kind, name))) => unsupported!(
                "{}: {} {name}: {reason}",
                ctx.origin.location(&self.program.files),
                kind.as_str()
            ),
            (other, _) => other,
        }
    }

    /// Pick one live allocation and constrain the complete input window to its extent.
    fn input_backing(
        &mut self,
        elem: TypeId,
        fresh: usize,
        non_nil: TermId,
        offset: TermId,
        cap: TermId,
        ctx: &CreationContext<'_>,
    ) -> Result<Vec<(usize, TermId)>, VcError> {
        let end = self
            .terms
            .fold_op(TermOp::Add, Ty::MathInt, vec![offset, cap]);
        let mut available = BTreeMap::new();
        for &global in &self.global_objects {
            let obj = &self.storage.objects[global];
            match self.program.underlying(obj.ty)? {
                Type::Array { elem: e, .. } if *e == elem => {
                    available.insert(global, TRUE);
                }
                Type::Slice { elem: e } if *e == elem => {
                    let Val::Slice(s) = self.storage.value(global)? else {
                        return invalid_ir!("invalid global slice");
                    };
                    let within = s.contains_window(&mut self.terms, offset, end);
                    s.merge_backings(&mut self.terms, within, &mut available);
                }
                _ => {}
            }
        }
        for (id, obj) in self.storage.objects.iter().enumerate() {
            if obj.input && obj.ty == elem && obj.backing_capacity.is_some() {
                available.insert(id, TRUE);
            }
        }
        let mut backing = Vec::with_capacity(available.len());
        let mut remaining = non_nil;
        for (id, guard) in available {
            let selected = if id == fresh {
                remaining
            } else {
                let pick = self.terms.fresh_var(Ty::Bool);
                let pick = self.terms.and(guard, pick);
                let selected = self.terms.and(remaining, pick);
                let skip = self.terms.not(pick);
                remaining = self.terms.and(remaining, skip);
                selected
            };
            let obj = &self.storage.objects[id];
            let extent = if let Some(capacity) = obj.backing_capacity {
                capacity
            } else if let Type::Array { len, .. } = self.program.underlying(obj.ty)? {
                self.terms.math_int(*len)
            } else {
                return invalid_ir!("invalid slice backing");
            };
            let fits = self.terms.le(end, extent);
            self.assumptions.push(Assumption {
                term: self.terms.implies(selected, fits),
                origin: ctx.origin.clone(),
            });
            backing.push((id, selected));
        }
        Ok(backing)
    }

    fn fresh_val(
        &mut self,
        id: TypeId,
        choice: Choice<'_>,
        ctx: &CreationContext<'a>,
    ) -> Result<Val, VcError> {
        let ty = self.program.underlying(id)?;
        if let Choice::Input { allow_pointer, .. } = choice {
            match ty {
                Type::Bool
                | Type::Int { .. }
                | Type::String
                | Type::Struct { .. }
                | Type::Array { .. }
                | Type::Slice { .. } => {}
                Type::Pointer { .. } if !allow_pointer => {
                    return unsupported!("second pointer level in symbolic input is unsupported");
                }
                Type::Pointer { .. } => {}
                _ => return unsupported!("symbolic harness input {ty:?}"),
            }
        }
        if matches!(choice, Choice::Payload)
            && match ty {
                Type::Struct { .. } => true,
                Type::Pointer { .. } => ctx.call.is_none(),
                _ => false,
            }
            && let Some(path) = nested_pointer_path(self.program, id)?
        {
            let created = if ctx.call.is_some() {
                String::new()
            } else {
                format!(" created at {}", ctx.origin.location(&self.program.files))
            };
            return unsupported!(
                "symbolic interface payload{created} has unsupported pointer at {path}"
            );
        }

        match ty {
            Type::Interface {
                open, implementors, ..
            } => {
                let tag = if *open {
                    let tag = self.terms.fresh_var(Ty::MathInt);
                    let zero = self.terms.math_int(0);
                    let nil = self.terms.eq(tag, zero);
                    let valid = self.tag_matches(tag, id)?;
                    let allowed = self.terms.or(nil, valid);
                    let nonneg = self.terms.le(zero, tag);
                    let term = self.terms.and(nonneg, allowed);
                    self.assumptions.push(Assumption {
                        term,
                        origin: ctx.origin.clone(),
                    });
                    tag
                } else {
                    self.reports
                        .record_implementors(self.program, id, &ctx.origin)?;
                    let mut tag = self.terms.math_int(0);
                    for t in implementors {
                        let sel = self.terms.fresh_var(Ty::Bool);
                        let lit = self.terms.math_int(t.0 + 1);
                        tag = self.terms.ite(sel, lit, tag);
                    }
                    tag
                };
                self.ifaces.boxes.push(IfaceBox {
                    values: HashMap::new(),
                    creation: Some(ctx.clone()),
                    witness: None,
                });
                Ok(Val::Iface {
                    tag,
                    payload: self.terms.math_int(self.ifaces.boxes.len()),
                })
            }
            Type::Struct { fields } => Ok(Val::Struct(
                fields
                    .iter()
                    .map(|f| {
                        let Choice::Input {
                            allow_pointer,
                            path,
                        } = choice
                        else {
                            return self.fresh_val(f.ty, Choice::Component, ctx);
                        };
                        if f.name == "_" {
                            return self.zero_val(f.ty);
                        }
                        let field = format!("{path}.{}", f.name);
                        let start = self.terms.table.len();
                        let value = self.fresh_val(
                            f.ty,
                            Choice::Input {
                                allow_pointer,
                                path: &field,
                            },
                            ctx,
                        )?;
                        if self.spec.private_inputs.contains_key(&field) {
                            self.reports
                                .private_inputs
                                .term_ranges
                                .insert(field, start..self.terms.table.len());
                        }
                        Ok(value)
                    })
                    .collect::<Result<_, _>>()?,
            )),
            Type::Pointer { elem, .. } => {
                let pointee = match choice {
                    _ if ctx.call.is_some() => return unsupported!("symbolic pointer result"),
                    Choice::Declaration => return unsupported!("symbolic pointer"),
                    Choice::Payload => Choice::Component,
                    Choice::Input { path, .. } => Choice::Input {
                        path,
                        allow_pointer: false,
                    },
                    _ => return self.zero_val(id),
                };
                let input_only = matches!(pointee, Choice::Input { .. });
                let data = self.fresh_val(*elem, pointee, ctx)?;
                // Callee stack slots are already allocated here and must stay out of caller input choices.
                let fresh = self.storage.alloc(*elem, data);
                self.storage.objects[fresh].input = input_only;
                let mut ptr = self.terms.math_int(0);
                for (j, obj) in self.storage.objects.iter().enumerate() {
                    if obj.backing_capacity.is_none()
                        && obj.ty == *elem
                        && (!input_only || obj.input)
                    {
                        let sel = self.terms.fresh_var(Ty::Bool);
                        let obj_id = self.terms.math_int(j + 1);
                        ptr = self.terms.ite(sel, obj_id, ptr);
                    }
                }
                if input_only {
                    for &global in &self.global_objects {
                        let obj = &self.storage.objects[global];
                        if let Type::Pointer { elem: target, .. } =
                            self.program.underlying(obj.ty)?
                            && target == elem
                            && let Val::Ptr(stored) = self.storage.value(global)?
                        {
                            let pick = self.terms.fresh_var(Ty::Bool);
                            ptr = self.terms.ite(pick, *stored, ptr);
                        }
                    }
                }
                Ok(Val::Ptr(ptr))
            }
            Type::Slice { elem }
                if matches!(
                    choice,
                    Choice::Declaration | Choice::Payload | Choice::Input { .. }
                ) && ctx.call.is_none() =>
            {
                let elem_ty = term_ty(self.program, *elem)?;
                let arr_ty = Ty::Array {
                    index: Box::new(Ty::MathInt),
                    elem: Box::new(elem_ty.clone()),
                };
                let raw = self.terms.fresh_var(arr_ty.clone());
                let arr = match elem_ty {
                    Ty::Int { .. } => self.terms.intern(TermOp::DomainArray, arr_ty, [raw]),
                    Ty::Bool | Ty::Str => raw,
                    _ => return unsupported!("non-scalar slice element"),
                };
                let is_input = matches!(choice, Choice::Input { .. });
                let max_capacity = self.terms.math_int(i64::MAX);
                let fresh_idx =
                    self.storage
                        .alloc_backing(*elem, Val::Array(arr), max_capacity, is_input);
                let non_nil = self.terms.fresh_var(Ty::Bool);
                let raw_len = self.terms.fresh_var(GO_INT);
                let raw_cap = self.terms.fresh_var(GO_INT);
                self.assume_domain(raw_len, ctx.origin.clone())?;
                self.assume_domain(raw_cap, ctx.origin.clone())?;
                let zero = self.terms.int_lit(0.into(), GO_INT);
                let nonneg = self.terms.le(zero, raw_len);
                let len_le_cap = self.terms.le(raw_len, raw_cap);
                let valid = self.terms.and(nonneg, len_le_cap);
                self.assumptions.push(Assumption {
                    term: valid,
                    origin: ctx.origin.clone(),
                });
                let len = self.terms.ite(non_nil, raw_len, zero);
                let cap = self.terms.ite(non_nil, raw_cap, zero);
                if is_input {
                    let raw_offset = self.terms.fresh_var(GO_INT);
                    self.assume_domain(raw_offset, ctx.origin.clone())?;
                    let offset_nonneg = self.terms.le(zero, raw_offset);
                    self.assumptions.push(Assumption {
                        term: offset_nonneg,
                        origin: ctx.origin.clone(),
                    });
                    let offset = self.terms.ite(non_nil, raw_offset, zero);
                    let backing =
                        self.input_backing(*elem, fresh_idx, non_nil, offset, cap, ctx)?;
                    Ok(Val::Slice(SliceHeader::with_offset(
                        backing, offset, len, cap,
                    )))
                } else {
                    Ok(Val::Slice(SliceHeader::new(
                        &mut self.terms,
                        vec![(fresh_idx, non_nil)],
                        len,
                        cap,
                    )))
                }
            }
            Type::Slice { .. } if matches!(choice, Choice::Component) && ctx.call.is_none() => {
                self.zero_val(id)
            }
            _ => {
                let var_tid = self.terms.fresh_var(term_ty(self.program, id)?);
                self.domain_value(id, ctx.origin.clone(), var_tid)
            }
        }
    }

    pub(crate) fn zero_val(&mut self, ty_id: TypeId) -> Result<Val, VcError> {
        Ok(match self.program.underlying(ty_id)? {
            Type::Pointer { .. } => Val::Ptr(self.terms.math_int(0)),
            Type::Interface { .. } => {
                let zero = self.terms.math_int(0);
                Val::Iface {
                    tag: zero,
                    payload: zero,
                }
            }
            Type::Slice { .. } => Val::Slice(SliceHeader::nil(&mut self.terms)),
            Type::Struct { fields } => Val::Struct(
                fields
                    .iter()
                    .map(|f| self.zero_val(f.ty))
                    .collect::<Result<_, _>>()?,
            ),
            Type::Array { elem, .. } => {
                let ty = term_ty(self.program, ty_id)?;
                let Val::Scalar(zero) = self.zero_val(*elem)? else {
                    return unsupported!("non-scalar array element");
                };
                Val::Array(self.terms.intern(TermOp::ConstArray, ty, [zero]))
            }
            source => Val::Scalar(self.terms.scalar_zero(scalar_ty(source, ty_id)?)?),
        })
    }

    /// Wraps `var_tid` in `Val` and records fixed-width integer range assumptions (per element for arrays).
    pub(crate) fn domain_value(
        &mut self,
        id: TypeId,
        origin: Origin,
        var_tid: TermId,
    ) -> Result<Val, VcError> {
        if let Type::Array { len, elem } = self.program.underlying(id)? {
            let elem_ty = term_ty(self.program, *elem)?;
            for i in 0..*len {
                let index = self.terms.math_int(i);
                let value = self
                    .terms
                    .intern(TermOp::Select, elem_ty.clone(), [var_tid, index]);
                self.assume_domain(value, origin.clone())?;
            }
            Ok(Val::Array(var_tid))
        } else {
            self.assume_domain(var_tid, origin)?;
            Ok(Val::Scalar(var_tid))
        }
    }

    pub(crate) fn assume_domain(&mut self, value: TermId, origin: Origin) -> Result<(), VcError> {
        if let Ty::Int { bits, signed } = *self.terms.ty(value) {
            let (modulus, half) = int_range(bits)
                .ok_or_else(|| tminus_ir::IrError::InvalidIr("zero-width integer type".into()))?;
            let (min, max) = if signed {
                (-&half, half - 1u8)
            } else {
                (BigInt::ZERO, modulus - 1u8)
            };
            let int_ty = Ty::Int { bits, signed };
            let min_tid = self.terms.intern(TermOp::Int(min), int_ty.clone(), []);
            let max_tid = self.terms.intern(TermOp::Int(max), int_ty, []);
            let lo = self.terms.le(min_tid, value);
            let hi = self.terms.le(value, max_tid);
            let term = self.terms.and(lo, hi);
            self.assumptions.push(Assumption { term, origin });
        }
        Ok(())
    }

    pub(crate) fn tag_matches(&mut self, tag: TermId, ty: TypeId) -> Result<TermId, VcError> {
        if let Some(&term) = self.ifaces.tag_cache.get(&(tag, ty)) {
            return Ok(term);
        }
        let term = self.compute_tag_match(tag, ty)?;
        self.ifaces.tag_cache.insert((tag, ty), term);
        Ok(term)
    }

    fn compute_tag_match(&mut self, tag: TermId, ty: TypeId) -> Result<TermId, VcError> {
        if let Type::Interface {
            implementors,
            method_count,
            open,
            ..
        } = self.program.underlying(ty)?
        {
            if *method_count == 0 && *open {
                let zero = self.terms.math_int(0);
                let nil = self.terms.eq(tag, zero);
                return Ok(self.terms.not(nil));
            }
            let mut matched = FALSE;
            if *open {
                let limit = self.terms.math_int(self.program.types.len());
                let unknown = self.terms.lt(limit, tag);
                let table = self.terms.intern(
                    TermOp::Var(format!("$implements_{}", ty.0)),
                    Ty::Array {
                        index: Box::new(Ty::MathInt),
                        elem: Box::new(Ty::Bool),
                    },
                    [],
                );
                let yes = self.terms.select(table, tag)?;
                matched = self.terms.and(unknown, yes);
            }
            for &t in implementors {
                let yes = self.tag_matches(tag, t)?;
                matched = self.terms.or(matched, yes);
            }
            return Ok(matched);
        }

        let lit = self.terms.math_int(ty.0 + 1);
        Ok(self.terms.eq(tag, lit))
    }

    /// Payloads are box IDs or selections between them. Following the selection
    /// structure reuses its conditions and leaves unrelated deferred boxes untouched.
    pub(crate) fn unbox(&mut self, payload: TermId, ty: TypeId) -> Result<Val, VcError> {
        if let Some(value) = self.ifaces.unbox_cache.get(&(payload, ty)) {
            return Ok(value.clone());
        }
        let node = self.terms.node(payload);
        match (&node.op, node.args.as_slice()) {
            (TermOp::Int(id), []) => {
                let idx = usize::try_from(id).ok().and_then(|n| n.checked_sub(1));
                if let Some(i) = idx.filter(|&i| i < self.ifaces.boxes.len())
                    && let Some(value) = self.box_value(i, ty)?
                {
                    return Ok(value);
                }
                self.zero_val(ty)
            }
            (TermOp::Ite, &[cond, yes, no]) => {
                let yes = self.unbox(yes, ty)?;
                let no = self.unbox(no, ty)?;
                let value = Val::mux(&mut self.terms, cond, &yes, &no)?;
                self.ifaces.unbox_cache.insert((payload, ty), value.clone());
                Ok(value)
            }
            _ => invalid_ir!("invalid interface payload term"),
        }
    }

    fn box_value(&mut self, i: usize, ty: TypeId) -> Result<Option<Val>, VcError> {
        if let Some(value) = self.ifaces.boxes[i].values.get(&ty) {
            return Ok(Some(value.clone()));
        }
        let Some(ctx) = self.ifaces.boxes[i].creation.clone() else {
            return Ok(None);
        };
        let witness = self.ifaces.boxes[i].witness.clone();
        let value = self.choose_val(ty, Choice::Payload, &ctx)?;
        if let Some((name, active)) = witness {
            self.record_value(
                WitnessScope::Reachable,
                &format!("{name} (payload)"),
                "",
                active,
                ty,
                &value,
            )?;
        }
        self.ifaces.boxes[i].values.insert(ty, value.clone());
        Ok(Some(value))
    }

    pub(crate) fn empty_slice_array(&mut self, elem: TypeId) -> Result<TermId, VcError> {
        let Val::Scalar(zero) = self.zero_val(elem)? else {
            return unsupported!("non-scalar slice element");
        };
        Ok(self.terms.const_array(zero))
    }

    pub(crate) fn record_initial_value(
        &mut self,
        decl: &LocalDecl,
        val: &Val,
        active: TermId,
    ) -> Result<(), VcError> {
        let label = format!("pre_{}", decl.name);
        let scope = WitnessScope::Reachable;
        match (val, self.program.underlying(decl.ty)?) {
            (Val::Ptr(ptr), Type::Pointer { elem, .. }) => {
                let value = self.deref(*ptr, *elem)?;
                let label = if matches!(value, Val::Struct(_)) {
                    label
                } else {
                    format!("*{label}")
                };
                self.record_value(scope, &label, "", active, *elem, &value)
            }
            (Val::Struct(_) | Val::Iface { .. }, _) => {
                self.record_value(scope, &label, "", active, decl.ty, val)
            }
            _ => Ok(()),
        }
    }

    pub(crate) fn record_input(
        &mut self,
        name: &str,
        ty: TypeId,
        val: &Val,
        active: TermId,
    ) -> Result<(), VcError> {
        // Replay rebuilds whole parameters, while witnesses list each field.
        if self.record_replay && self.reports.replay_error.is_none() {
            match self.replay_shape(ty, val, REPLAY_DEPTH) {
                Ok(value) => self.reports.replay_inputs.push(ReplayInput {
                    name: name.into(),
                    ty,
                    value,
                }),
                Err(err) => self.reports.replay_error = Some(format!("input {name}: {err}")),
            }
        }
        self.record_input_witness(name, ty, val, active)
    }

    fn record_input_witness(
        &mut self,
        name: &str,
        ty: TypeId,
        val: &Val,
        active: TermId,
    ) -> Result<(), VcError> {
        let input_type = self.program.underlying(ty)?;
        if let (Val::Struct(values), Type::Struct { fields }) = (val, input_type) {
            for (field, value) in fields.iter().zip(values) {
                if field.name == "_" {
                    continue;
                }
                self.record_input_witness(
                    &format!("{name}.{}", field.name),
                    field.ty,
                    value,
                    active,
                )?;
            }
            return Ok(());
        }
        let scope = WitnessScope::Input;
        self.record_value(scope, &format!("input {name}"), "", active, ty, val)?;
        if let (Val::Ptr(ptr), Type::Pointer { elem, .. }) = (val, input_type) {
            let data = self.deref(*ptr, *elem)?;
            let zero = self.terms.math_int(0);
            let nil = self.terms.eq(*ptr, zero);
            let nonnil = self.terms.not(nil);
            let guard = self.terms.and(active, nonnil);
            self.record_value(scope, &format!("*input {name}"), "", guard, *elem, &data)?;
        }
        Ok(())
    }

    /// Initial value structure of a harness input, read before the harness writes to it.
    fn replay_shape(
        &mut self,
        ty: TypeId,
        val: &Val,
        depth: usize,
    ) -> Result<ReplayShape<TermId>, VcError> {
        let Some(depth) = depth.checked_sub(1) else {
            return unsupported!("replay input nests more than {REPLAY_DEPTH} levels");
        };
        let scalar = |ty: &Type| match ty {
            Type::Int { .. } => Ok(ReplayScalar::Int),
            Type::Bool => Ok(ReplayScalar::Bool),
            Type::String => Ok(ReplayScalar::String),
            other => unsupported!("replay of {other:?}"),
        };
        Ok(match (self.program.underlying(ty)?, val) {
            (Type::Struct { fields }, Val::Struct(values)) => ReplayShape::Struct(
                fields
                    .iter()
                    .zip(values)
                    .map(|(f, v)| self.replay_shape(f.ty, v, depth))
                    .collect::<Result<_, _>>()?,
            ),
            (Type::Pointer { elem, .. }, Val::Ptr(id)) => {
                let pointee = self.deref(*id, *elem)?;
                ReplayShape::Pointer {
                    id: *id,
                    pointee: Box::new(self.replay_shape(*elem, &pointee, depth)?),
                }
            }
            (Type::Array { len, elem }, Val::Array(term)) => ReplayShape::Array {
                elem: scalar(self.program.underlying(*elem)?)?,
                len: *len,
                term: *term,
            },
            (Type::Slice { elem }, Val::Slice(slice)) => ReplayShape::Slice {
                elem: scalar(self.program.underlying(*elem)?)?,
                offset: slice.offset,
                len: slice.len,
                cap: slice.cap,
                backings: slice
                    .backing
                    .iter()
                    .map(|&(object, selected)| {
                        Ok(ReplayBacking {
                            object,
                            selected,
                            contents: self.storage.backing_array(object)?,
                        })
                    })
                    .collect::<Result<_, VcError>>()?,
            },
            (ty, Val::Scalar(term)) => ReplayShape::Scalar(scalar(ty)?, *term),
            (ty, _) => return unsupported!("replay of {ty:?}"),
        })
    }

    /// Package variables keep `input` set for pointer choices, so they are classified first.
    pub(crate) fn replay_objects(&self) -> Vec<ReplayObject> {
        let mut objects: Vec<_> = self
            .storage
            .objects
            .iter()
            .map(|obj| {
                if obj.input {
                    ReplayObject::Input
                } else {
                    ReplayObject::Outside
                }
            })
            .collect();
        for (&index, global) in self.global_objects.iter().zip(&self.program.globals) {
            // Variables of other packages carry a qualified name.
            objects[index] = if global.name.contains('.') {
                ReplayObject::Outside
            } else {
                ReplayObject::Global(global.name.clone())
            };
        }
        objects
    }

    /// Projects an operand into the `TermId` bound inside a `Raw` or contract predicate.
    pub(crate) fn binding(
        &mut self,
        frame: &Frame,
        op: &Operand,
        name: &str,
    ) -> Result<TermId, VcError> {
        let ty = self.operand_type(frame, op)?;
        match self.program.underlying(ty)? {
            Type::Pointer {
                zero_size: true, ..
            } if matches!(op, Operand::Value { .. }) => {
                unsupported!("binding {name}: raw SMT cannot observe pointers to zero-size type")
            }
            Type::Slice { elem } if frame.func == self.spec.harness => {
                let empty = self.empty_slice_array(*elem)?;
                match op {
                    Operand::Value { id } => {
                        let (slice, backing) = frame.slice_snapshot(*id)?;
                        Ok(slice.view(&mut self.terms, backing, empty))
                    }
                    Operand::Const { .. } => {
                        Ok(SliceHeader::nil(&mut self.terms).view(&mut self.terms, empty, empty))
                    }
                }
            }
            Type::Interface {
                open, implementors, ..
            } => {
                let Val::Iface { tag, .. } = self.eval_operand(frame, op)? else {
                    return invalid_ir!("expected interface binding");
                };
                if *open {
                    return Ok(tag);
                }
                let mut res = self.terms.math_int(0);
                for (i, &t) in implementors.iter().enumerate() {
                    let matched = self.tag_matches(tag, t)?;
                    let ord = self.terms.math_int(i + 1);
                    res = self.terms.ite(matched, ord, res);
                }
                Ok(res)
            }
            Type::Struct { .. } => {
                let v = self.eval_operand(frame, op)?;
                let mut leaves = Vec::new();
                self.struct_leaves(ty, &v, &mut leaves, None)
                    .map_err(|err| match err {
                        VcError::Unsupported(reason) => VcError::Unsupported(format!(
                            "spec {} binding {name}: {reason}",
                            self.spec.id
                        )),
                        other => other,
                    })?;
                let zero = self.terms.math_int(0);
                let mut arr = self.terms.const_array(zero);
                for (i, leaf) in leaves.into_iter().enumerate() {
                    let index = self.terms.math_int(i);
                    arr = self.terms.store(arr, index, leaf)?;
                }
                Ok(arr)
            }
            _ => self.eval_scalar(frame, op),
        }
    }

    pub(crate) fn struct_leaves(
        &mut self,
        ty: TypeId,
        v: &Val,
        out: &mut Vec<TermId>,
        mut pointees: Option<&mut Vec<TypeId>>,
    ) -> Result<(), VcError> {
        match (self.program.underlying(ty)?, v) {
            (Type::Struct { fields }, Val::Struct(values)) => {
                for (f, v) in fields.iter().zip(values) {
                    self.struct_leaves(f.ty, v, out, pointees.as_deref_mut())?;
                }
            }
            (Type::Array { len, elem }, Val::Array(arr)) => {
                for i in 0..*len {
                    let index = self.terms.math_int(i);
                    let item = self.terms.select(*arr, index)?;
                    self.struct_leaves(*elem, &Val::Scalar(item), out, pointees.as_deref_mut())?;
                }
            }
            (Type::Bool, Val::Scalar(b)) => {
                let (yes, no) = (self.terms.math_int(1), self.terms.math_int(0));
                out.push(self.terms.ite(*b, yes, no));
            }
            (Type::External { name }, _) if name == "func" => {
                return unsupported!(
                    "whole struct snapshot with function field: observe the field directly"
                );
            }
            (Type::External { .. }, _) => {
                return unsupported!(
                    "whole struct snapshot with external field: observe the field directly"
                );
            }
            (Type::String, _) if pointees.is_none() => {
                return unsupported!(
                    "whole struct snapshot with string field: observe the field directly"
                );
            }
            (
                Type::Pointer {
                    zero_size: true, ..
                },
                _,
            ) if pointees.is_none() => {
                return unsupported!("whole struct snapshot with pointers to zero-size type");
            }
            (Type::Pointer { elem, .. }, Val::Ptr(ptr)) => {
                out.push(*ptr);
                if let Some(path) = pointees {
                    if path.contains(&ty) {
                        return unsupported!("recursive opaque input");
                    }
                    path.push(ty);
                    let value = self.deref(*ptr, *elem)?;
                    self.struct_leaves(*elem, &value, out, Some(path))?;
                    path.pop();
                }
            }
            (_, Val::Ptr(t) | Val::Scalar(t)) => out.push(*t),
            _ => return unsupported!("struct snapshot field"),
        }
        Ok(())
    }

    fn function_result(
        &mut self,
        ty: TypeId,
        site: &Origin,
        symbol: &str,
        inputs: &[TermId],
    ) -> Result<Val, VcError> {
        match self.program.underlying(ty)? {
            Type::Struct { fields } => Ok(Val::Struct(
                fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        self.function_result(f.ty, site, &format!("{symbol}.{i}"), inputs)
                    })
                    .collect::<Result<_, _>>()?,
            )),
            Type::Bool
            | Type::Int { .. }
            | Type::String
            | Type::Array { .. }
            | Type::External { .. } => {
                let term = self.terms.intern(
                    TermOp::Apply(symbol.into()),
                    term_ty(self.program, ty)?,
                    inputs,
                );
                self.domain_value(ty, site.clone(), term)
            }
            _ => unsupported!("opaque function requires a scalar, array or struct result"),
        }
    }

    pub(crate) fn record_value(
        &mut self,
        scope: WitnessScope,
        label: &str,
        suffix: &str,
        active: TermId,
        ty: TypeId,
        val: &Val,
    ) -> Result<(), VcError> {
        let mut name = format!("{label}{suffix}");
        let term = match val {
            Val::Struct(values) => {
                if let Type::Struct { fields } = self.program.underlying(ty)? {
                    for (f, v) in fields.iter().zip(values) {
                        if scope == WitnessScope::Input && f.name == "_" {
                            continue;
                        }
                        self.record_value(
                            scope,
                            &format!("{label}.{}", f.name),
                            suffix,
                            active,
                            f.ty,
                            v,
                        )?;
                    }
                }
                return Ok(());
            }
            Val::Iface { tag, payload } => {
                if let TermOp::Int(id) = &self.terms.node(*payload).op
                    && let Ok(n) = usize::try_from(id)
                    && let Some(b) = n.checked_sub(1).and_then(|i| self.ifaces.boxes.get_mut(i))
                    && b.creation.is_some()
                {
                    b.witness = Some((name.clone(), active));
                }
                name.push_str(" (type tag)");
                *tag
            }
            Val::Scalar(t) | Val::Array(t) | Val::Ptr(t) => *t,
            Val::Slice(slice) => {
                let Type::Slice { elem } = self.program.underlying(ty)? else {
                    return Ok(());
                };
                let empty = self.empty_slice_array(*elem)?;
                let backing = slice.snapshot(&mut self.terms, &self.storage, empty)?;
                slice.view(&mut self.terms, backing, empty)
            }
        };
        if matches!(scope, WitnessScope::Reachable)
            && suffix.is_empty()
            && matches!(self.terms.node(term).op, TermOp::Int(_) | TermOp::Bool(_))
        {
            return Ok(());
        }
        self.reports.model_values.push(ModelValue {
            scope,
            name,
            term,
            active,
            ty,
        });
        Ok(())
    }
}
