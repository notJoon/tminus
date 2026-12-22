//! Symbolic execution of a spec harness into verification conditions.

use std::collections::HashMap;

use num_bigint::BigInt;
use tminus_ir::ir::{
    Func, FuncId, Op, Operand, Place, Program, Spec, Stmt, StmtOrigin, TrapKind, Type, TypeId,
    ValueId,
};
use tminus_ir::term::{TermId, TermOp, Ty};
use tminus_ir::{
    Assumption, CallAssumptionKind, CheckedProgram, IrError, Obligation, ObligationKind, Origin,
    RawBind, RawId, RawSmt, ReplayCapture, VerificationConditions, WitnessScope,
};

use crate::call::ActiveCall;
use crate::slice::SliceHeader;
use crate::state::{Frame, Storage, Val};
use crate::term::{FALSE, LoopCache, TRUE, Terms};
use crate::value::{Choice, CreationContext, InterfaceStore, ReportSink};
use crate::{VcError, at, at_mut, term_ty};

pub(crate) const MAX_INLINE_DEPTH: usize = 12;

/// Generates verification conditions by symbolically executing `program.specs[spec_index]`.
///
/// # Side Effects
///
/// Spawns a scoped OS thread with a 512 MiB stack to accommodate deep symbolic execution
/// recursion. Returns [`VcError::ExecutionStack`] if the OS rejects the thread allocation.
///
/// # Errors
///
/// - [`VcError::Ir`] if `spec_index` is out of range or runtime IR invariants fail.
/// - [`VcError::Unsupported`] if the harness uses an unsupported Go or spec feature.
/// - [`VcError::ExecutionStack`] if the execution thread cannot be spawned.
pub fn generate(
    program: &CheckedProgram,
    spec_index: usize,
) -> Result<VerificationConditions, VcError> {
    generate_with_options(program, spec_index, false)
}

/// Generates verification conditions and captures the inputs for native playback.
pub fn generate_for_replay(
    program: &CheckedProgram,
    spec_index: usize,
) -> Result<VerificationConditions, VcError> {
    generate_with_options(program, spec_index, true)
}

fn generate_with_options(
    program: &CheckedProgram,
    spec_index: usize,
    record_replay: bool,
) -> Result<VerificationConditions, VcError> {
    const EXECUTION_STACK_BYTES: usize = 512 * 1024 * 1024;
    let spec = program.spec(spec_index)?;
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(EXECUTION_STACK_BYTES)
            .spawn_scoped(scope, || generate_on_stack(program, spec, record_replay))
            .map_err(|e| VcError::ExecutionStack(e.to_string()))?
            .join()
            .expect("VC generation thread panicked")
    })
}

fn generate_on_stack(
    program: &Program,
    spec: &Spec,
    record_replay: bool,
) -> Result<VerificationConditions, VcError> {
    if !program.init_funcs.is_empty() {
        return unsupported!("init functions");
    }

    let opaque = spec
        .opaque
        .iter()
        .map(|n| (n.as_str(), CallAssumptionKind::Opaque))
        .chain(
            spec.opaque_function
                .iter()
                .map(|n| (n.as_str(), CallAssumptionKind::OpaqueFunction)),
        )
        .collect();

    let mut exec = Executor {
        program,
        spec,
        record_replay,
        storage: Storage::default(),
        global_objects: Vec::with_capacity(program.globals.len()),
        terms: Terms::new(),
        ifaces: InterfaceStore::default(),
        reports: ReportSink::default(),
        raws: Vec::new(),
        assumptions: Vec::new(),
        obligations: Vec::new(),
        call_counts: HashMap::new(),
        opaque,
        explicit_panic: None,
    };

    for g in &program.globals {
        let zero = exec.zero_val(g.ty)?;
        let obj = exec.storage.alloc(g.ty, zero);
        exec.storage.objects[obj].input = true;
        exec.global_objects.push(obj);
    }
    let mut entry_path = TRUE;
    if !program.func(program.global_init)?.body.is_empty() {
        let init = exec.run_func(program.global_init, Vec::new(), TRUE, None)?;
        entry_path = init.normal_exit(&mut exec.terms);
    }

    if entry_path != FALSE {
        exec.explicit_panic = Some(FALSE);
        let harness = exec.run_func(spec.harness, Vec::new(), entry_path, None)?;
        if !harness.results.is_empty() {
            return invalid_ir!("harness {} must not return values", spec.id);
        }
    }

    for id in spec.contracts.keys() {
        let name = program.contract_name(*id)?;
        if !exec.reports.applied_contracts.contains_key(id) {
            return invalid_ir!(
                "spec {} contracts[{name}]: no predicate applied at an abstract call",
                spec.id
            );
        }
    }

    Ok(VerificationConditions {
        replay: record_replay.then(|| ReplayCapture {
            objects: exec.replay_objects(),
            inputs: match exec.reports.replay_error.take() {
                Some(reason) => Err(reason),
                None => Ok(std::mem::take(&mut exec.reports.replay_inputs)),
            },
        }),
        private_inputs: exec.reports.private_inputs,
        applied_contracts: exec.reports.applied_contracts,
        spec: spec.id.clone(),
        smt_defs: spec.smt_defs.iter().map(|d| d.text.clone()).collect(),
        model_values: exec.reports.model_values,
        call_assumptions: exec.reports.call_assumptions,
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
    pub record_replay: bool,
    pub storage: Storage,
    pub global_objects: Vec<usize>,
    pub terms: Terms,
    pub ifaces: InterfaceStore<'a>,
    pub reports: ReportSink<'a>,
    raws: Vec<RawSmt>,
    pub assumptions: Vec<Assumption>,
    obligations: Vec<Obligation>,
    pub call_counts: HashMap<ActiveCall, usize>,
    pub opaque: HashMap<&'a str, CallAssumptionKind>,
    /// Set only while executing the harness and its callees.
    pub explicit_panic: Option<TermId>,
}

impl<'a> Executor<'a> {
    pub(crate) fn run_func(
        &mut self,
        func_id: FuncId,
        args: Vec<Val>,
        path: TermId,
        dispatch_site: Option<(FuncId, &StmtOrigin)>,
    ) -> Result<Frame, VcError> {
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
        if !func.results.is_empty() && func.falls_through() {
            return invalid_ir!("function {} finished without returning", func.name);
        }
        if frame.results.is_empty() {
            for &ty in &func.results {
                frame.results.push(self.zero_val(ty)?);
            }
        }
        Ok(frame)
    }

    fn exec_block(
        &mut self,
        func: &Func,
        frame: &mut Frame,
        block: &'a [Stmt],
    ) -> Result<(), VcError> {
        for stmt in block {
            if frame.returned == TRUE || frame.unsupported == TRUE {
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
                let choice = if let Some(name) = input {
                    Choice::Input {
                        allow_pointer: true,
                        path: name,
                    }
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
                let dst_ty = term_ty(self.program, func.value_ty(*dst)?)?;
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
                self.reports.private_inputs.premises.push(term);
                self.assumptions.push(Assumption {
                    term,
                    origin: frame.to_origin(origin),
                });
                Ok(())
            }

            Stmt::Trap {
                origin,
                trap: TrapKind::Unsupported,
                reason,
                ..
            } => {
                self.unsupported_site(frame, origin, active, reason.clone());
                Ok(())
            }
            Stmt::Trap {
                origin, trap, cond, ..
            } => {
                let cond = self.eval_bool(frame, cond, "Trap")?;
                self.trap(frame, origin, active, *trap, cond);
                Ok(())
            }

            Stmt::Assert {
                origin,
                cond,
                locals,
            } => {
                let predicate = self.eval_bool(frame, cond, "Assert")?;
                let guard = if self.spec.allow_panic {
                    let guard = self.terms.or(active, self.explicit_panic.unwrap_or(FALSE));
                    let stopped = self.terms.or(frame.exhausted, frame.unsupported);
                    let live = self.terms.not(stopped);
                    self.terms.and(guard, live)
                } else {
                    active
                };
                let Some(index) = self.add_obligation(Obligation {
                    reason: None,
                    kind: ObligationKind::Postcondition,
                    guard,
                    predicate,
                    origin: frame.to_origin(origin),
                }) else {
                    return Ok(());
                };
                for local in locals {
                    let decl = func.local(*local)?;
                    let val = self.read_place(frame, &Place::Local { local: *local })?;
                    self.record_value(
                        WitnessScope::Claim(index),
                        &decl.name,
                        "",
                        active,
                        decl.ty,
                        &val,
                    )?;
                }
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
                let mut cache = LoopCache::default();
                for iteration in 0..=fuel {
                    if frame.active(&mut self.terms) == FALSE {
                        break;
                    }
                    self.exec_block(func, frame, head)?;
                    let live = frame.active(&mut self.terms);
                    if live == FALSE {
                        break;
                    }
                    let mut c = self.eval_scalar(frame, cond)?;
                    // Harness assertions can also run on explicit panic paths.
                    if !self.spec.allow_panic || frame.func != self.spec.harness {
                        c = self.terms.loop_condition(c, live, &mut cache);
                        if c == FALSE {
                            break;
                        }
                    }
                    frame.path = self.terms.and(live, c);
                    if iteration == fuel {
                        let predicate = self.terms.not(c);
                        self.add_obligation(Obligation {
                            reason: None,
                            kind: ObligationKind::LoopExhaustion,
                            guard: live,
                            predicate,
                            origin: frame.to_origin(origin),
                        });
                        frame.exhausted = self.terms.or(frame.exhausted, frame.path);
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

    fn add_obligation(&mut self, obligation: Obligation) -> Option<usize> {
        if obligation.guard == FALSE {
            return None;
        }
        let index = self.obligations.len();
        self.obligations.push(obligation);
        Some(index)
    }

    fn unsupported_site(
        &mut self,
        frame: &mut Frame,
        origin: &StmtOrigin,
        active: TermId,
        reason: Option<String>,
    ) {
        self.add_obligation(Obligation {
            kind: ObligationKind::Trap(TrapKind::Unsupported),
            reason,
            guard: active,
            predicate: FALSE,
            origin: Origin {
                span: origin.span,
                ..frame.to_origin(origin)
            },
        });
        frame.unsupported = self.terms.or(frame.unsupported, active);
    }

    pub(crate) fn trap(
        &mut self,
        frame: &mut Frame,
        origin: &StmtOrigin,
        active: TermId,
        trap: TrapKind,
        condition: TermId,
    ) {
        if ObligationKind::Trap(trap).is_unsupported() {
            self.unsupported_site(frame, origin, active, None);
            return;
        }
        if trap.panics() {
            let panic = self.terms.and(active, condition);
            frame.panicked = self.terms.or(frame.panicked, panic);
            if trap == TrapKind::Panic
                && let Some(seen) = &mut self.explicit_panic
            {
                *seen = self.terms.or(*seen, panic);
                if self.spec.allow_panic {
                    return;
                }
            }
        }
        let predicate = self.terms.not(condition);
        self.add_obligation(Obligation {
            reason: None,
            kind: ObligationKind::Trap(trap),
            guard: active,
            predicate,
            origin: frame.to_origin(origin),
        });
    }

    pub(crate) fn operand_type(&self, frame: &Frame, op: &Operand) -> Result<TypeId, VcError> {
        match op {
            Operand::Value { id } => Ok(self.program.func(frame.func)?.value_ty(*id)?),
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
                .filter(|&i| {
                    self.storage
                        .objects
                        .get(i)
                        .is_some_and(|o| o.backing_capacity.is_none() && o.ty == ty)
                })
                .ok_or_else(|| IrError::InvalidIr("invalid object ID".into()))?;
            return Ok(vec![(i, TRUE)]);
        }
        let mut candidates = Vec::new();
        for (i, obj) in self.storage.objects.iter().enumerate() {
            if obj.backing_capacity.is_none() && obj.ty == ty {
                let obj_id = self.terms.math_int(i + 1);
                candidates.push((i, self.terms.eq(id, obj_id)));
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
                    .ok_or_else(|| IrError::InvalidIr("missing local address".into()))?,
                TRUE,
            )]),
            Place::Global { global } => Ok(vec![(
                *at(&self.global_objects, global.0, "GlobalId")?,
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
            Place::Global { global } => {
                let i = *at(&self.global_objects, global.0, "GlobalId")?;
                Ok(self.storage.value(i)?.clone())
            }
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
        }
    }

    fn write_place(&mut self, frame: &mut Frame, place: &Place, val: Val) -> Result<(), VcError> {
        match place {
            Place::Local { local } => match frame.addresses.get(local) {
                Some(&i) => *self.storage.value_mut(i)? = val,
                None => *at_mut(&mut frame.locals, local.0, "LocalId")? = val,
            },
            Place::Global { global } => {
                let i = *at(&self.global_objects, global.0, "GlobalId")?;
                *self.storage.value_mut(i)? = val;
            }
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
            Operand::Value { id } => Ok(frame.value(*id)?.clone()),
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
            } => match term_ty(self.program, *ty)? {
                int_ty @ Ty::Int { .. } => {
                    let n = match int {
                        Some(s) => s.parse::<BigInt>().map_err(|e| {
                            IrError::InvalidIr(format!("invalid int constant {s:?}: {e}"))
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
        let snapshot = match &val {
            Val::Slice(slice) if frame.func == self.spec.harness => {
                let ty = self.program.func(frame.func)?.value_ty(dst)?;
                let Type::Slice { elem } = self.program.underlying(ty)? else {
                    return invalid_ir!("slice has non-slice SSA type");
                };
                let empty = self.empty_slice_array(*elem)?;
                Some(slice.snapshot(&mut self.terms, &self.storage, empty)?)
            }
            _ => None,
        };
        frame.define(dst, val, snapshot)
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
