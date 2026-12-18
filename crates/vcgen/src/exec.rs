//! Symbolic execution of a spec harness into verification conditions.

use std::collections::{BTreeMap, HashMap, HashSet};

use num_bigint::BigInt;

use crate::call::ActiveCall;
use crate::ir::{
    self, ContractId, Func, FuncId, LabelId, Op, Operand, Place, Program, Span, Spec, SpecPath,
    Stmt, TrapKind, Type, TypeId, VERSION, ValueId,
};
use crate::slice::SliceHeader;
use crate::state::{Frame, SsaValue, Storage, Val};
use crate::term::{FALSE, TRUE, TermId, TermOp, Terms, Ty};
use crate::value::{CallMode, Choice, CreationContext, IfaceBox};
use crate::{
    Assumption, CallAssumption, ModelValue, Obligation, ObligationKind, Origin, RawBind, RawId,
    RawSmt, VcError, VerificationConditions, at, at_mut,
};

pub(crate) const MAX_INLINE_DEPTH: usize = 12;

/// Generates verification conditions by symbolically executing the harness of `spec`.
/// Call [`crate::validate()`] once after deserializing a program.
pub fn generate(program: &Program, spec: &Spec) -> Result<VerificationConditions, VcError> {
    const EXECUTION_STACK_BYTES: usize = 512 * 1024 * 1024;
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(EXECUTION_STACK_BYTES)
            .spawn_scoped(scope, || generate_on_stack(program, spec))
            .map_err(|e| VcError::Unsupported(format!("allocate execution stack: {e}")))?
            .join()
            .expect("VC generation thread panicked")
    })
}

fn generate_on_stack(program: &Program, spec: &Spec) -> Result<VerificationConditions, VcError> {
    if program.version != VERSION {
        return Err(VcError::UnsupportedVersion(program.version));
    }
    if !program.globals.is_empty() || !program.init_funcs.is_empty() {
        return unsupported!("globals and init functions");
    }
    if !program.func(program.global_init)?.body.is_empty() {
        return unsupported!("non-empty global_init");
    }

    let opaque = spec
        .opaque
        .iter()
        .map(|n| (n.as_str(), CallMode::Opaque))
        .chain(
            spec.opaque_function
                .iter()
                .map(|n| (n.as_str(), CallMode::Function)),
        )
        .collect();

    let mut exec = Executor {
        program,
        spec,
        storage: Storage::default(),
        terms: Terms::new(),
        applied_contracts: BTreeMap::new(),
        boxes: Vec::new(),
        tag_cache: HashMap::new(),
        unbox_cache: HashMap::new(),
        raws: Vec::new(),
        assumptions: Vec::new(),
        obligations: Vec::new(),
        call_counts: HashMap::new(),
        opaque,
        seen_assumptions: HashSet::new(),
        seen_implementors: HashSet::new(),
        model_values: Vec::new(),
        call_assumptions: Vec::new(),
        explicit_panic: FALSE,
    };

    let (results, _) = exec.run_func(spec.harness, Vec::new(), TRUE, None)?;
    if !results.is_empty() {
        return invalid_ir!("harness {} must not return values", spec.id);
    }

    for id in spec.contracts.keys() {
        let name = program.contract_name(*id)?;
        if !exec.applied_contracts.contains_key(id) {
            return invalid_ir!(
                "spec {} contracts[{name}]: no predicate applied at an abstract call",
                spec.id
            );
        }
    }

    Ok(VerificationConditions {
        applied_contracts: exec.applied_contracts,
        spec: spec.id.clone(),
        smt_defs: spec.smt_defs.iter().map(|d| d.text.clone()).collect(),
        model_values: exec.model_values,
        call_assumptions: exec.call_assumptions,
        terms: exec.terms.table,
        raws: exec.raws,
        assumptions: exec.assumptions,
        obligations: exec.obligations,
    })
}

/// Mutable symbolic execution state for a single spec harness.
pub(crate) struct Executor<'a> {
    pub program: &'a Program,
    pub spec: &'a Spec,
    pub storage: Storage,
    pub terms: Terms,
    pub applied_contracts: BTreeMap<ContractId, Vec<(TermId, TermId)>>,
    pub boxes: Vec<IfaceBox<'a>>,
    pub tag_cache: HashMap<(TermId, TypeId), TermId>,
    pub unbox_cache: HashMap<(TermId, TypeId), Val>,
    raws: Vec<RawSmt>,
    pub assumptions: Vec<Assumption>,
    obligations: Vec<Obligation>,
    pub call_counts: HashMap<ActiveCall, usize>,
    pub opaque: HashMap<&'a str, CallMode>,
    pub seen_assumptions: HashSet<(String, &'static str, &'a str, Option<&'a str>)>,
    pub seen_implementors: HashSet<(TypeId, Option<Span>, Option<SpecPath>)>,
    pub model_values: Vec<ModelValue>,
    pub call_assumptions: Vec<CallAssumption>,
    pub explicit_panic: TermId,
}

impl<'a> Executor<'a> {
    pub(crate) fn run_func(
        &mut self,
        func_id: FuncId,
        args: Vec<Val>,
        path: TermId,
        dispatch_site: Option<(FuncId, &ir::Origin)>,
    ) -> Result<(Vec<Val>, TermId), VcError> {
        let func = self.program.func(func_id)?;
        if args.len() != func.params.len() {
            return invalid_ir!(
                "call to {}: got {} args, expected {}",
                func.name,
                args.len(),
                func.params.len()
            );
        }

        let mut locals = func
            .locals
            .iter()
            .map(|loc| self.zero_val(loc.ty))
            .collect::<Result<Vec<_>, _>>()?;
        for (&param_id, arg) in func.params.iter().zip(args) {
            *at_mut(&mut locals, param_id.0, "param LocalId")? = arg;
        }

        let mut frame = Frame::new(
            func_id,
            func,
            locals,
            path,
            dispatch_site.and_then(|(_, o)| o.span),
            &mut self.storage,
        )?;

        let key = dispatch_site.map_or(ActiveCall::Function(func_id), |(caller, o)| {
            ActiveCall::Dispatch(caller, o.stmt)
        });
        *self.call_counts.entry(key).or_default() += 1;
        let exec_res = self.exec_block(func, &mut frame, &func.body);
        let count = self.call_counts.get_mut(&key).unwrap();
        *count -= 1;
        if *count == 0 {
            self.call_counts.remove(&key);
        }
        exec_res?;

        if frame.jumped.iter().any(Option::is_some) {
            return invalid_ir!("unresolved jump in {}", func.name);
        }
        if !func.results.is_empty() && falls_through(&func.body) {
            return invalid_ir!("function {} finished without returning", func.name);
        }
        if frame.results.is_empty() {
            for &ty in &func.results {
                frame.results.push(self.zero_val(ty)?);
            }
        }
        Ok((frame.results, frame.panicked))
    }

    fn exec_block(
        &mut self,
        func: &Func,
        frame: &mut Frame,
        block: &'a [Stmt],
    ) -> Result<(), VcError> {
        for stmt in block {
            if frame.returned == TRUE {
                break;
            }
            self.exec_stmt(func, frame, stmt)?;
        }
        Ok(())
    }

    fn exec_stmt(&mut self, func: &Func, frame: &mut Frame, stmt: &'a Stmt) -> Result<(), VcError> {
        if let Stmt::Label { target, .. } = stmt {
            *at_mut(&mut frame.jumped, target.0, "LabelId")? = None;
            return Ok(());
        }
        if let Stmt::Unwind { body, .. } = stmt {
            // A new panic stops this action but still allows earlier defers to run.
            let pending = std::mem::replace(&mut frame.panicked, FALSE);
            self.exec_block(func, frame, body)?;
            frame.panicked = self.terms.or(pending, frame.panicked);
            return Ok(());
        }
        let active = frame.active(&mut self.terms);
        if active == FALSE && frame.func != self.spec.harness {
            return Ok(());
        }
        if frame.func != self.spec.harness
            && matches!(
                stmt,
                Stmt::Raw { .. } | Stmt::Assume { .. } | Stmt::Assert { .. }
            )
        {
            return invalid_ir!("{} statement outside harness", stmt.name());
        }

        match stmt {
            Stmt::Assign {
                dst,
                src,
                decl_init,
                ..
            } => {
                let val = self.eval_operand(frame, src)?;
                if frame.func == self.spec.harness
                    && *decl_init
                    && let Place::Local { local } = dst
                {
                    self.record_initial_value(func.local(*local)?, &val, active)?;
                }
                let old = self.read_place(frame, dst)?;
                let val = Val::mux(&mut self.terms, active, &val, &old)?;
                self.write_place(frame, dst, val)
            }
            Stmt::AddrOf { dst, src, .. } => {
                let mut id = self.terms.math_int(0);
                for (i, guard) in self.place_objects(frame, src)? {
                    let obj = self.terms.math_int(i + 1);
                    id = self.terms.ite(guard, obj, id);
                }
                self.set_value(frame, *dst, Val::Ptr(id))
            }
            Stmt::New { dst, ty, .. } => {
                let value = self.zero_val(*ty)?;
                let idx = self.storage.alloc(*ty, value);
                let id = self.terms.math_int(idx + 1);
                self.set_value(frame, *dst, Val::Ptr(id))
            }
            Stmt::Load { dst, src, .. } => {
                let val = self.read_place(frame, src)?;
                self.set_value(frame, *dst, val)
            }

            Stmt::Eval {
                dst,
                op,
                args,
                ty,
                origin,
            } => {
                if matches!(op, Op::Len | Op::Cap) && *ty != func.value_ty(*dst)? {
                    return invalid_ir!("{op:?} requires int result");
                }
                let value = self.eval(frame, *op, args, *ty, origin, active)?;
                self.set_value(frame, *dst, value)
            }

            Stmt::Call {
                dsts,
                callee,
                args,
                origin,
            } => self.exec_call(func, frame, dsts, callee, args, origin, active),

            Stmt::Choose { origin, dst, input } => {
                let id = func.value_ty(*dst)?;
                if frame.func != self.spec.harness
                    && (input.is_some() || !matches!(self.program.underlying(id)?, Type::Bool))
                {
                    return invalid_ir!("only evaluation order choices allowed outside harness");
                }
                let ctx = CreationContext {
                    origin: frame.to_origin(origin),
                    call: None,
                };
                let choice = if input.is_some() {
                    Choice::Input { root: true }
                } else {
                    Choice::Declaration
                };
                let val = self.choose_val(id, choice, &ctx)?;
                if let Some(name) = input {
                    self.record_input(name, id, &val, active)?;
                }
                self.set_value(frame, *dst, val)
            }

            Stmt::Raw {
                origin,
                dst,
                text,
                binds,
            } => {
                let dst_ty = self.program.term_ty(func.value_ty(*dst)?)?;
                let mut bindings = Vec::with_capacity(binds.len());
                for b in binds {
                    let ty = self.operand_type(frame, &b.val)?;
                    if !b.referenced
                        && matches!(
                            self.program.underlying(ty)?,
                            Type::Pointer {
                                zero_size: true,
                                ..
                            }
                        )
                    {
                        continue;
                    }
                    let term = self.binding(frame, &b.val, &b.name)?;
                    let bind = RawBind {
                        ty: Some(ty),
                        name: b.name.clone(),
                        role: b.role,
                        referenced: b.referenced,
                    };
                    bindings.push((bind, term));
                }
                let tid = self.raw_term(frame.to_origin(origin), text, dst_ty, bindings);
                self.set_value(frame, *dst, Val::Scalar(tid))
            }

            Stmt::Assume { origin, cond } => {
                let cond = self.eval_bool(frame, cond, "Assume")?;
                let term = self.terms.implies(active, cond);
                self.assumptions.push(Assumption {
                    term,
                    origin: frame.to_origin(origin),
                });
                Ok(())
            }

            Stmt::Trap { origin, trap, cond } => {
                let cond = self.eval_bool(frame, cond, "Trap")?;
                self.trap(frame, origin, active, *trap, cond);
                Ok(())
            }

            Stmt::Assert {
                origin,
                cond,
                locals,
            } => {
                for local in locals {
                    let decl = func.local(*local)?;
                    let val = self.read_place(frame, &Place::Local { local: *local })?;
                    self.record_value(
                        crate::WitnessScope::Claim(self.obligations.len()),
                        &decl.name,
                        "",
                        active,
                        decl.ty,
                        &val,
                    )?;
                }
                let predicate = self.eval_bool(frame, cond, "Assert")?;
                let guard = if self.spec.allow_panic {
                    self.terms.or(active, self.explicit_panic)
                } else {
                    active
                };
                self.obligations.push(Obligation {
                    kind: ObligationKind::Postcondition,
                    guard,
                    predicate,
                    origin: frame.to_origin(origin),
                });
                Ok(())
            }

            Stmt::Return { vals, .. } => {
                if vals.len() != func.results.len() {
                    return invalid_ir!(
                        "return arity {} does not match {}",
                        vals.len(),
                        func.results.len()
                    );
                }
                let mut results = Vec::with_capacity(vals.len());
                for (i, v) in vals.iter().enumerate() {
                    let val = self.eval_operand(frame, v)?;
                    results.push(match frame.results.get(i) {
                        Some(old) => Val::mux(&mut self.terms, active, &val, old)?,
                        None => val,
                    });
                }
                frame.results = results;
                frame.returned = self.terms.or(frame.returned, active);
                Ok(())
            }

            Stmt::If {
                cond, then, els, ..
            } => {
                let c = self.eval_bool(frame, cond, "If")?;
                if c == TRUE || c == FALSE {
                    return self.exec_block(func, frame, if c == TRUE { then } else { els });
                }
                let path = frame.path;
                let mut yes = frame.clone();
                let before = self.storage.objects.clone();
                yes.path = self.terms.and(active, c);
                self.exec_block(func, &mut yes, then)?;
                // Restore existing objects and keep newly allocated IDs.
                let then_objects = self.storage.objects[..before.len()].to_vec();
                self.storage.objects[..before.len()].clone_from_slice(&before);
                let nc = self.terms.not(c);
                frame.path = self.terms.and(active, nc);
                self.exec_block(func, frame, els)?;
                frame.path = path;
                self.storage
                    .merge_objects(&then_objects, c, &mut self.terms)?;
                frame.merge(yes, c, &mut self.terms)
            }

            Stmt::Loop {
                head,
                cond,
                body,
                post,
                origin,
            } => {
                let fuel = *self
                    .spec
                    .func_loop_fuel
                    .get(&frame.func)
                    .unwrap_or(&self.spec.loop_fuel);
                let path = frame.path;
                let mark = frame.defined_values.len();
                let (outer_break, outer_continue) = (frame.broke, frame.continued);
                frame.path = active;
                for iteration in 0..=fuel {
                    if frame.active(&mut self.terms) == FALSE {
                        break;
                    }
                    self.exec_block(func, frame, head)?;
                    let live = frame.active(&mut self.terms);
                    if live == FALSE {
                        break;
                    }
                    let c = self.eval_scalar(frame, cond)?;
                    frame.path = self.terms.and(live, c);
                    if iteration == fuel {
                        let predicate = self.terms.not(c);
                        self.obligations.push(Obligation {
                            kind: ObligationKind::LoopExhaustion,
                            guard: live,
                            predicate,
                            origin: frame.to_origin(origin),
                        });
                        break;
                    }
                    self.exec_block(func, frame, body)?;
                    frame.continued = outer_continue;
                    self.exec_block(func, frame, post)?;
                    frame.clear_values_since(mark);
                }
                frame.broke = outer_break;
                frame.continued = outer_continue;
                frame.path = path;
                frame.clear_values_since(mark);
                Ok(())
            }

            Stmt::Break { .. } => {
                frame.broke = self.terms.or(frame.broke, active);
                Ok(())
            }
            Stmt::Continue { .. } => {
                frame.continued = self.terms.or(frame.continued, active);
                Ok(())
            }
            Stmt::Jump { target, .. } => {
                let slot = at_mut(&mut frame.jumped, target.0, "LabelId")?;
                *slot = Some(self.terms.or(slot.unwrap_or(FALSE), active));
                Ok(())
            }
            Stmt::Label { .. } | Stmt::Unwind { .. } => unreachable!(),
        }
    }

    pub(crate) fn trap(
        &mut self,
        frame: &mut Frame,
        origin: &ir::Origin,
        active: TermId,
        trap: TrapKind,
        condition: TermId,
    ) {
        let panic = self.terms.and(active, condition);
        frame.panicked = self.terms.or(frame.panicked, panic);
        if trap == TrapKind::Panic {
            self.explicit_panic = self.terms.or(self.explicit_panic, panic);
            if self.spec.allow_panic {
                return;
            }
        }
        let predicate = self.terms.not(condition);
        self.obligations.push(Obligation {
            kind: ObligationKind::Trap(trap),
            guard: active,
            predicate,
            origin: frame.to_origin(origin),
        });
    }

    pub(crate) fn operand_type(&self, frame: &Frame, op: &Operand) -> Result<TypeId, VcError> {
        match op {
            Operand::Value { id } => self.program.func(frame.func)?.value_ty(*id),
            Operand::Const { ty, .. } => Ok(*ty),
        }
    }

    pub(crate) fn pointer(
        &mut self,
        frame: &Frame,
        ptr: &Operand,
    ) -> Result<(TermId, TypeId), VcError> {
        let Type::Pointer { elem, .. } = self.program.ty(self.operand_type(frame, ptr)?)? else {
            return invalid_ir!("deref requires pointer");
        };
        let Val::Ptr(id) = self.eval_operand(frame, ptr)? else {
            return invalid_ir!("deref requires pointer value");
        };
        Ok((id, *elem))
    }

    /// Resolves a concrete or symbolic pointer ID into matching `(object_index, guard)` pairs.
    pub(crate) fn object_candidates(
        &mut self,
        id: TermId,
        ty: TypeId,
    ) -> Result<Vec<(usize, TermId)>, VcError> {
        if let TermOp::Int(n) = &self.terms.node(id).op {
            if *n == BigInt::ZERO {
                return Ok(Vec::new());
            }
            let i = usize::try_from(n)
                .ok()
                .and_then(|n| n.checked_sub(1))
                .filter(|&i| self.storage.objects.get(i).is_some_and(|o| o.ty == ty))
                .ok_or_else(|| VcError::InvalidIr("invalid object ID".into()))?;
            return Ok(vec![(i, TRUE)]);
        }
        let mut candidates = Vec::new();
        for (i, obj) in self.storage.objects.iter().enumerate() {
            if obj.ty == ty {
                let obj_id = self.terms.math_int(i + 1);
                candidates.push((i, self.terms.intern(TermOp::Eq, Ty::Bool, [id, obj_id])));
            }
        }
        Ok(candidates)
    }

    fn place_objects(&mut self, frame: &Frame, p: &Place) -> Result<Vec<(usize, TermId)>, VcError> {
        match p {
            Place::Local { local } => Ok(vec![(
                *frame
                    .addresses
                    .get(local)
                    .ok_or_else(|| VcError::InvalidIr("missing local address".into()))?,
                TRUE,
            )]),
            Place::Deref { ptr } => {
                let (id, ty) = self.pointer(frame, ptr)?;
                self.object_candidates(id, ty)
            }
            Place::FieldOf { base, field } => {
                let mut objects = self.place_objects(frame, base)?;
                for (parent, _) in &mut objects {
                    *parent = self.storage.field_object(self.program, *parent, *field)?;
                }
                Ok(objects)
            }
            _ => unsupported!("address of place"),
        }
    }

    pub(crate) fn deref(&mut self, id: TermId, ty: TypeId) -> Result<Val, VcError> {
        let mut value = self.zero_val(ty)?;
        for (i, selected) in self.object_candidates(id, ty)? {
            value = Val::mux(&mut self.terms, selected, self.storage.value(i)?, &value)?;
        }
        Ok(value)
    }

    pub(crate) fn slice_bound(&mut self, frame: &Frame, op: &Operand) -> Result<TermId, VcError> {
        let value = self.eval_scalar(frame, op)?;
        if !matches!(self.terms.ty(value), Ty::Int { .. }) {
            return invalid_ir!("slice bound requires an integer");
        }
        Ok(value)
    }

    fn slice_index(
        &mut self,
        frame: &Frame,
        slice: &Operand,
        index: &Operand,
    ) -> Result<(SliceHeader, TypeId, TermId), VcError> {
        let Type::Slice { elem } = self.program.underlying(self.operand_type(frame, slice)?)?
        else {
            return invalid_ir!("slice index requires a slice");
        };
        let Val::Slice(header) = self.eval_operand(frame, slice)? else {
            return invalid_ir!("expected slice value");
        };
        let idx = self.slice_bound(frame, index)?;
        Ok((header, *elem, idx))
    }

    fn read_place(&mut self, frame: &Frame, place: &Place) -> Result<Val, VcError> {
        match place {
            Place::Local { local } => match frame.addresses.get(local) {
                Some(&i) => Ok(self.storage.value(i)?.clone()),
                None => Ok(at(&frame.locals, local.0, "LocalId")?.clone()),
            },
            Place::Deref { ptr } => {
                let (id, ty) = self.pointer(frame, ptr)?;
                self.deref(id, ty)
            }
            Place::FieldOf { base, field } => {
                let Val::Struct(fields) = self.read_place(frame, base)? else {
                    return invalid_ir!("expected struct");
                };
                Ok(at(&fields, *field, "field")?.clone())
            }
            Place::SliceIndex { slice, index } => {
                let (header, elem, idx) = self.slice_index(frame, slice, index)?;
                let Val::Scalar(zero) = self.zero_val(elem)? else {
                    return unsupported!("non-scalar slice element");
                };
                header
                    .read(&mut self.terms, &self.storage, idx, zero)
                    .map(Val::Scalar)
            }
            Place::Index { base, index } => {
                let Val::Array(arr) = self.read_place(frame, base)? else {
                    return invalid_ir!("index requires array");
                };
                let idx = self.eval_scalar(frame, index)?;
                Ok(Val::Scalar(self.terms.select(arr, idx)?))
            }
            other => unsupported!("load source {other:?}"),
        }
    }

    fn write_place(&mut self, frame: &mut Frame, place: &Place, val: Val) -> Result<(), VcError> {
        match place {
            Place::Local { local } => match frame.addresses.get(local) {
                Some(&i) => *self.storage.value_mut(i)? = val,
                None => *at_mut(&mut frame.locals, local.0, "LocalId")? = val,
            },
            Place::Deref { ptr } => {
                let (id, ty) = self.pointer(frame, ptr)?;
                for (i, selected) in self.object_candidates(id, ty)? {
                    let updated =
                        Val::mux(&mut self.terms, selected, &val, self.storage.value(i)?)?;
                    *self.storage.value_mut(i)? = updated;
                }
            }
            Place::FieldOf { base, field } => {
                let Val::Struct(mut fields) = self.read_place(frame, base)? else {
                    return invalid_ir!("expected struct");
                };
                *at_mut(&mut fields, *field, "field")? = val;
                self.write_place(frame, base, Val::Struct(fields))?;
            }
            Place::SliceIndex { slice, index } => {
                let (header, _, idx) = self.slice_index(frame, slice, index)?;
                let Val::Scalar(value) = val else {
                    return unsupported!("non-scalar slice element");
                };
                header.write(&mut self.terms, &mut self.storage, idx, value)?;
            }
            Place::Index { base, index } => {
                let Val::Array(arr) = self.read_place(frame, base)? else {
                    return invalid_ir!("index requires array");
                };
                let Val::Scalar(value) = val else {
                    return unsupported!("non-scalar array element");
                };
                let idx = self.eval_scalar(frame, index)?;
                let updated = self.terms.store(arr, idx, value)?;
                self.write_place(frame, base, Val::Array(updated))?;
            }
            other => return unsupported!("assignment target {other:?}"),
        }
        Ok(())
    }

    /// Raw SMT metadata and term arguments must use the same binding order.
    pub(crate) fn raw_term(
        &mut self,
        origin: Origin,
        text: &str,
        ty: Ty,
        bindings: Vec<(RawBind, TermId)>,
    ) -> TermId {
        let id = RawId(self.raws.len() as u32);
        let (binds, args): (_, Vec<_>) = bindings.into_iter().unzip();
        self.raws.push(RawSmt {
            text: text.into(),
            binds,
            origin,
        });
        self.terms.intern(TermOp::Raw(id), ty, args)
    }

    pub(crate) fn eval_operand(&mut self, frame: &Frame, op: &Operand) -> Result<Val, VcError> {
        match op {
            Operand::Value { id } => Ok(frame.value(*id)?.load()),
            Operand::Const { ty, .. }
                if matches!(
                    self.program.underlying(*ty)?,
                    Type::Pointer { .. }
                        | Type::Slice { .. }
                        | Type::Interface { .. }
                        | Type::External { .. }
                ) =>
            {
                self.zero_val(*ty)
            }
            Operand::Const {
                ty,
                int,
                bool: b,
                string_hex,
            } => match self.program.term_ty(*ty)? {
                int_ty @ Ty::Int { .. } => {
                    let n = match int {
                        Some(s) => s.parse::<BigInt>().map_err(|e| {
                            VcError::InvalidIr(format!("invalid int constant {s:?}: {e}"))
                        })?,
                        None => BigInt::ZERO,
                    };
                    Ok(Val::Scalar(self.terms.int_lit(n, int_ty)))
                }
                Ty::Str => Ok(Val::Scalar(self.terms.string_literal(string_hex)?)),
                Ty::Bool => Ok(Val::Scalar(Terms::bool_term(*b))),
                other => unsupported!("constant of type {other:?}"),
            },
        }
    }

    pub(crate) fn eval_scalar(&mut self, frame: &Frame, op: &Operand) -> Result<TermId, VcError> {
        match self.eval_operand(frame, op)? {
            Val::Scalar(id) | Val::Ptr(id) | Val::Array(id) | Val::Iface { tag: id, .. } => Ok(id),
            other => unsupported!("non-scalar operand {other:?}"),
        }
    }

    fn eval_bool(&mut self, frame: &Frame, op: &Operand, ctx: &str) -> Result<TermId, VcError> {
        let id = self.eval_scalar(frame, op)?;
        if *self.terms.ty(id) != Ty::Bool {
            return invalid_ir!("{ctx} condition is not Bool");
        }
        Ok(id)
    }

    pub(crate) fn set_value(
        &mut self,
        frame: &mut Frame,
        dst: ValueId,
        val: Val,
    ) -> Result<(), VcError> {
        let value = match val {
            Val::Slice(slice) if frame.func == self.spec.harness => {
                let ty = self.program.func(frame.func)?.value_ty(dst)?;
                let Type::Slice { elem } = self.program.underlying(ty)? else {
                    return invalid_ir!("slice has non-slice SSA type");
                };
                let empty = self.empty_slice_array(*elem)?;
                let backing = slice.snapshot(&mut self.terms, &self.storage, empty)?;
                SsaValue::CapturedSlice(slice, backing)
            }
            value => SsaValue::Live(value),
        };
        frame.define(dst, value)
    }
}

/// Pure control-flow exit summary of an IR block.
#[derive(Clone, Default)]
struct BlockExit {
    live: bool,
    broke: bool,
    jumps: HashSet<LabelId>,
}

fn union_jumps<const N: usize>(sets: [HashSet<LabelId>; N]) -> HashSet<LabelId> {
    sets.into_iter().flatten().collect()
}

/// Conservative static check for whether control can reach the end of `body`
/// without returning or unconditionally panicking. Keep in sync with `ircheck`.
fn falls_through(body: &[Stmt]) -> bool {
    let exit = eval_block_exit(body, HashSet::new());
    exit.live || !exit.jumps.is_empty()
}

fn eval_block_exit(block: &[Stmt], pending: HashSet<LabelId>) -> BlockExit {
    let init = BlockExit {
        live: true,
        broke: false,
        jumps: pending,
    };
    block.iter().fold(init, |mut flow, stmt| match stmt {
        Stmt::Label { target, .. } => {
            let resumed = flow.jumps.remove(target);
            BlockExit {
                live: flow.live || resumed,
                ..flow
            }
        }
        _ if !flow.live => flow,
        Stmt::Jump { target, .. } => {
            flow.jumps.insert(*target);
            BlockExit {
                live: false,
                ..flow
            }
        }
        Stmt::Return { .. }
        | Stmt::Continue { .. }
        | Stmt::Trap {
            trap: TrapKind::Panic,
            cond: Operand::Const { bool: true, .. },
            ..
        } => BlockExit {
            live: false,
            ..flow
        },
        Stmt::Break { .. } => BlockExit {
            live: false,
            broke: true,
            ..flow
        },
        Stmt::Unwind { body, .. } => {
            let inner = eval_block_exit(body, flow.jumps);
            BlockExit {
                live: inner.live,
                broke: flow.broke || inner.broke,
                jumps: inner.jumps,
            }
        }
        Stmt::If { then, els, .. } => {
            let yes = eval_block_exit(then, HashSet::new());
            let no = eval_block_exit(els, HashSet::new());
            BlockExit {
                live: yes.live || no.live,
                broke: flow.broke || yes.broke || no.broke,
                jumps: union_jumps([flow.jumps, yes.jumps, no.jumps]),
            }
        }
        Stmt::Loop {
            head,
            cond,
            body,
            post,
            ..
        } => {
            let h = eval_block_exit(head, HashSet::new());
            let b = eval_block_exit(body, h.jumps);
            let p = eval_block_exit(post, b.jumps);
            let exits = h.broke || b.broke || p.broke;
            let infinite = matches!(cond, Operand::Const { bool: true, .. });
            BlockExit {
                live: exits || !infinite,
                broke: flow.broke,
                jumps: union_jumps([flow.jumps, p.jumps]),
            }
        }
        _ => flow,
    })
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
