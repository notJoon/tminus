//! Symbolic execution of a spec harness into verification conditions.

use std::collections::{BTreeMap, HashMap, HashSet};

use num_bigint::BigInt;

use crate::call::ActiveCall;
use crate::ir::{
    self, ContractId, Func, FuncId, LabelId, Op, Operand, Place, Program, Span, Spec, SpecPath,
    Stmt, TrapKind, Type, TypeId, VERSION, ValueId,
};
use crate::state::{Frame, SliceHeader, Storage, Val};
use crate::term::{FALSE, GO_INT, TRUE, TermId, TermOp, Terms, Ty};
use crate::value::{CallMode, Choice, CreationContext, IfaceBox};
use crate::{
    Assumption, CallAssumption, ModelValue, Obligation, ObligationKind, RawBind, RawId, RawSmt,
    VcError, VerificationConditions, at, at_mut,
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
    pub raws: Vec<RawSmt>,
    pub assumptions: Vec<Assumption>,
    pub obligations: Vec<Obligation>,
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
        if !func.results.is_empty() && falls_through(&func.body, true, &mut HashSet::new()) {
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
                    let decl = func.local(*local)?;
                    let label = format!("pre_{}", decl.name);
                    match (&val, self.program.underlying(decl.ty)?) {
                        (Val::Ptr(ptr), Type::Pointer { elem }) => {
                            let value = self.deref(*ptr, *elem)?;
                            let label = if matches!(value, Val::Struct(_)) {
                                label
                            } else {
                                format!("*{label}")
                            };
                            self.record_value(
                                crate::WitnessScope::Reachable,
                                &label,
                                "",
                                active,
                                *elem,
                                &value,
                            )?;
                        }
                        (Val::Struct(_) | Val::Iface { .. }, _) => {
                            self.record_value(
                                crate::WitnessScope::Reachable,
                                &label,
                                "",
                                active,
                                decl.ty,
                                &val,
                            )?;
                        }
                        _ => {}
                    }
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
                op: Op::Slice,
                args,
                ..
            } => {
                let [base, lo, hi] = args.as_slice() else {
                    return invalid_ir!("slice arity");
                };
                if active == FALSE {
                    let nil = self.zero_val(func.value_ty(*dst)?)?;
                    return self.set_value(frame, *dst, nil);
                }
                let lo = self.slice_bound(frame, lo)?;
                let hi = self.slice_bound(frame, hi)?;
                let (backing, offset, cap) = match self.eval_operand(frame, base)? {
                    Val::Slice(parent) => (parent.backing, parent.offset, parent.cap),
                    _ => {
                        let (id, ty) = self.pointer(frame, base)?;
                        let Type::Array { len, .. } = self.program.underlying(ty)? else {
                            return invalid_ir!("array slice base");
                        };
                        if let (TermOp::Int(start), TermOp::Int(end)) =
                            (&self.terms.node(lo).op, &self.terms.node(hi).op)
                            && (start < &BigInt::ZERO || start > end || end > &BigInt::from(*len))
                        {
                            return invalid_ir!("invalid constant array slice bounds");
                        }
                        (
                            self.object_candidates(id, ty)?,
                            self.terms.int_lit(0.into(), GO_INT),
                            self.terms.int_lit((*len).into(), GO_INT),
                        )
                    }
                };
                // Bounds are checked by the preceding traps. Preserve the backing beyond hi.
                let slice = SliceHeader {
                    backing,
                    offset: self.terms.fold_op(TermOp::Add, GO_INT, vec![offset, lo]),
                    len: self.terms.fold_op(TermOp::Sub, GO_INT, vec![hi, lo]),
                    cap: self.terms.fold_op(TermOp::Sub, GO_INT, vec![cap, lo]),
                };
                self.set_value(frame, *dst, Val::Slice(slice))
            }
            Stmt::Eval {
                dst,
                op: op @ (Op::Len | Op::Cap),
                args,
                ty,
                origin,
            } => {
                let [arg] = args.as_slice() else {
                    return invalid_ir!("{op:?} expects one argument");
                };
                let result_ty = self.program.term_ty(*ty)?;
                if result_ty != GO_INT || *ty != func.value_ty(*dst)? {
                    return invalid_ir!("{op:?} requires int result");
                }
                let term = match self.eval_operand(frame, arg)? {
                    Val::Slice(slice) => {
                        if *op == Op::Cap {
                            slice.cap
                        } else {
                            slice.len
                        }
                    }
                    Val::Scalar(s) if *op == Op::Len && *self.terms.ty(s) == Ty::Str => {
                        if let TermOp::StringLiteral(hex) = &self.terms.node(s).op {
                            let byte_len = (hex.len() / 2) as u64;
                            self.terms.int_lit(byte_len.into(), result_ty)
                        } else {
                            let len_term = self.terms.intern(
                                TermOp::Apply("$str_len".into()),
                                result_ty.clone(),
                                [s],
                            );
                            let zero = self.terms.int_lit(0.into(), result_ty.clone());
                            let max64 = self.terms.int_lit(i64::MAX.into(), result_ty);
                            let non_neg = self.terms.intern(TermOp::Le, Ty::Bool, [zero, len_term]);
                            let in_range =
                                self.terms.intern(TermOp::Le, Ty::Bool, [len_term, max64]);
                            let empty = self.terms.intern(
                                TermOp::StringLiteral(String::new()),
                                Ty::Str,
                                [],
                            );
                            let is_empty = self.terms.eq(s, empty);
                            let zero_len = self.terms.eq(len_term, zero);
                            let consistent = self.terms.eq(is_empty, zero_len);
                            let in_range = self.terms.and(non_neg, in_range);
                            let cond = self.terms.and(in_range, consistent);
                            self.assumptions.push(crate::Assumption {
                                term: cond,
                                origin: frame.to_origin(origin),
                            });
                            len_term
                        }
                    }
                    _ => return invalid_ir!("invalid {op:?} operand"),
                };
                self.set_value(frame, *dst, Val::Scalar(term))
            }
            Stmt::Eval {
                dst,
                op: Op::Panicked,
                ..
            } => {
                if frame.func != self.spec.harness {
                    return invalid_ir!("panicked outside harness");
                }
                self.set_value(frame, *dst, Val::Scalar(self.explicit_panic))
            }
            Stmt::Eval {
                dst,
                op: op @ (Op::TypeIs | Op::TypeAssert),
                args,
                ty,
                origin,
            } => {
                let [receiver] = args.as_slice() else {
                    return invalid_ir!("type assertion arity");
                };
                let Val::Iface { tag, payload } = self.eval_operand(frame, receiver)? else {
                    return invalid_ir!("expected interface");
                };
                self.record_implementors(*ty, &frame.to_origin(origin))?;
                let matches = self.tag_matches(tag, *ty)?;
                let value = if *op == Op::TypeIs {
                    Val::Scalar(matches)
                } else {
                    let zero = self.zero_val(*ty)?;
                    if matches == FALSE {
                        zero
                    } else {
                        let val = if matches!(zero, Val::Iface { .. }) {
                            Val::Iface { tag, payload }
                        } else {
                            self.unbox(payload, *ty)?
                        };
                        Val::mux(&mut self.terms, matches, &val, &zero)?
                    }
                };
                self.set_value(frame, *dst, value)
            }
            Stmt::Eval {
                dst,
                op: Op::Convert,
                args,
                ty,
                origin,
            } if matches!(self.program.underlying(*ty)?, Type::Interface { .. }) => {
                let [arg] = args.as_slice() else {
                    return invalid_ir!(
                        "{}: interface convert expects one operand, got {}",
                        frame.to_origin(origin).location(&self.program.files),
                        args.len()
                    );
                };
                let value = match self.eval_operand(frame, arg)? {
                    val @ Val::Iface { .. } => val,
                    val => {
                        let source = self.operand_type(frame, arg)?;
                        self.boxes.push(IfaceBox {
                            values: HashMap::from([(source, val)]),
                            creation: None,
                            witness: None,
                        });
                        Val::Iface {
                            tag: self.terms.math_int(source.0 + 1),
                            payload: self.terms.math_int(self.boxes.len()),
                        }
                    }
                };
                self.set_value(frame, *dst, value)
            }
            Stmt::Eval {
                dst, op, args, ty, ..
            } => {
                let res_ty = self.program.term_ty(*ty)?;
                let term_args = args
                    .iter()
                    .map(|arg| self.eval_scalar(frame, arg))
                    .collect::<Result<Vec<_>, _>>()?;
                let tid = if matches!(op, Op::Eq | Op::Ne)
                    && term_args.len() == 2
                    && matches!(self.terms.ty(term_args[0]), Ty::Array { .. })
                {
                    let id = self.operand_type(frame, &args[0])?;
                    let Type::Array { len, .. } = self.program.underlying(id)? else {
                        return invalid_ir!("array comparison");
                    };
                    // SMT arrays are total. Go equality only compares in-bounds elements.
                    let mut equal = TRUE;
                    for i in 0..*len {
                        let idx = self.terms.math_int(i);
                        let a = self.terms.select(term_args[0], idx)?;
                        let b = self.terms.select(term_args[1], idx)?;
                        let same = self.terms.eq(a, b);
                        equal = self.terms.and(equal, same);
                    }
                    if *op == Op::Eq {
                        equal
                    } else {
                        self.terms.not(equal)
                    }
                } else {
                    self.terms.eval_op(*op, res_ty, term_args)?
                };
                self.set_value(frame, *dst, Val::Scalar(tid))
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
                    let scope = crate::WitnessScope::Input;
                    self.record_value(scope, &format!("input {name}"), "", active, id, &val)?;
                    if let (Val::Ptr(ptr), Type::Pointer { elem }) =
                        (&val, self.program.underlying(id)?)
                    {
                        let data = self.deref(*ptr, *elem)?;
                        let zero = self.terms.math_int(0);
                        let nil = self.terms.eq(*ptr, zero);
                        let nonnil = self.terms.not(nil);
                        let guard = self.terms.and(active, nonnil);
                        self.record_value(
                            scope,
                            &format!("*input {name}"),
                            "",
                            guard,
                            *elem,
                            &data,
                        )?;
                    }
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
                let mut bind_terms = Vec::with_capacity(binds.len());
                let mut typed_binds = Vec::with_capacity(binds.len());
                for b in binds {
                    bind_terms.push(self.binding(frame, &b.val, &b.name)?);
                    typed_binds.push(RawBind {
                        ty: Some(self.operand_type(frame, &b.val)?),
                        name: b.name.clone(),
                        role: b.role,
                        referenced: b.referenced,
                    });
                }
                let raw_id = RawId(self.raws.len() as u32);
                self.raws.push(RawSmt {
                    text: text.clone(),
                    binds: typed_binds,
                    origin: frame.to_origin(origin),
                });
                let tid = self.terms.intern(TermOp::Raw(raw_id), dst_ty, bind_terms);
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

    fn pointer(&mut self, frame: &Frame, ptr: &Operand) -> Result<(TermId, TypeId), VcError> {
        let Type::Pointer { elem } = self.program.ty(self.operand_type(frame, ptr)?)? else {
            return invalid_ir!("deref requires pointer");
        };
        let Val::Ptr(id) = self.eval_operand(frame, ptr)? else {
            return invalid_ir!("deref requires pointer value");
        };
        Ok((id, *elem))
    }

    /// Resolves a concrete or symbolic pointer ID into matching `(object_index, guard)` pairs.
    fn object_candidates(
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
        let physical = self
            .terms
            .fold_op(TermOp::Add, Ty::MathInt, vec![header.offset, idx]);
        Ok((header, *elem, physical))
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
                let Val::Scalar(mut value) = self.zero_val(elem)? else {
                    return unsupported!("non-scalar slice element");
                };
                for (id, selected) in header.backing {
                    let v = self.terms.select(self.storage.backing_array(id)?, idx)?;
                    value = self.terms.ite(selected, v, value);
                }
                Ok(Val::Scalar(value))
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
                for (id, selected) in header.backing {
                    let old = self.storage.backing_array(id)?;
                    let updated = self.terms.store(old, idx, value)?;
                    *self.storage.value_mut(id)? =
                        Val::Array(self.terms.ite(selected, updated, old));
                }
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

    pub(crate) fn eval_operand(&mut self, frame: &Frame, op: &Operand) -> Result<Val, VcError> {
        match op {
            Operand::Value { id } => frame
                .values
                .get(id.0 as usize)
                .and_then(Option::as_ref)
                .cloned()
                .ok_or_else(|| {
                    VcError::InvalidIr(format!("ValueId {} used before definition", id.0))
                }),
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
                Ty::Str => {
                    if !string_hex.len().is_multiple_of(2)
                        || !string_hex
                            .bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                    {
                        return invalid_ir!("string literal requires lowercase hex bytes");
                    }
                    Ok(Val::Scalar(self.terms.intern(
                        TermOp::StringLiteral(string_hex.clone()),
                        Ty::Str,
                        [],
                    )))
                }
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
        if frame.func == self.spec.harness
            && let Val::Slice(slice) = &val
        {
            let ty = self.operand_type(frame, &Operand::Value { id: dst })?;
            let Type::Slice { elem } = self.program.underlying(ty)? else {
                return invalid_ir!("slice has non-slice SSA type");
            };
            let mut backing = self.empty_slice_array(*elem)?;
            for &(index, selected) in &slice.backing {
                let array = self.storage.backing_array(index)?;
                backing = self.terms.ite(selected, array, backing);
            }
            frame.slice_backings.insert(dst, backing);
        }
        let slot = at_mut(&mut frame.values, dst.0, "ValueId")?;
        if slot.is_some() {
            return invalid_ir!("ValueId {} defined more than once", dst.0);
        }
        *slot = Some(val);
        frame.defined_values.push(dst);
        Ok(())
    }
}

/// Conservative static check for whether control can reach the end of `block` without returning or panicking.
fn falls_through(block: &[Stmt], mut live: bool, jumps: &mut HashSet<LabelId>) -> bool {
    for stmt in block {
        match stmt {
            Stmt::Label { target, .. } => live |= jumps.remove(target),
            Stmt::Jump { target, .. } if live => {
                jumps.insert(*target);
                live = false;
            }
            Stmt::Return { .. }
            | Stmt::Trap {
                trap: TrapKind::Panic,
                cond: Operand::Const { bool: true, .. },
                ..
            } => live = false,
            Stmt::If { then, els, .. } if live => {
                let y = falls_through(then, true, jumps);
                let n = falls_through(els, true, jumps);
                live = y || n;
            }
            _ => {}
        }
    }
    live
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
