//! Symbolic execution of a spec harness into verification conditions.

use num_bigint::BigInt;
use std::collections::{HashMap, HashSet};

use crate::ir::{
    self, BindRole, CalleeKind, Func, FuncId, Op, Operand, Place, Program, Stmt, Type, TypeId,
};
use crate::state::{Frame, Object, ObjectData, SliceHeader, Storage, Val};
use crate::term::{self, SliceWindow, TermId, TermOp, TermTable, Ty, int_range};
use crate::{
    Assumption, CallAssumption, Obligation, ObligationKind, Origin, RawBind, RawId, RawSmt,
    VcError, VerificationConditions,
};

/// Generates verification conditions by symbolically executing the harness of `spec`.
/// Call [`crate::validate`] once after deserializing a program.
pub fn generate(program: &Program, spec: &ir::Spec) -> Result<VerificationConditions, VcError> {
    const EXECUTION_STACK_BYTES: usize = 512 * 1024 * 1024;
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .stack_size(EXECUTION_STACK_BYTES)
            .spawn_scoped(scope, || generate_on_stack(program, spec))
            .map_err(|e| VcError::Unsupported(format!("allocate execution stack: {e}")))?;
        worker.join().expect("VC generation thread panicked")
    })
}

const MAX_INLINE_DEPTH: usize = 12;

fn generate_on_stack(
    program: &Program,
    spec: &ir::Spec,
) -> Result<VerificationConditions, VcError> {
    if program.version != ir::VERSION {
        return Err(VcError::UnsupportedVersion(program.version));
    }
    if !program.globals.is_empty() || !program.init_funcs.is_empty() {
        return Err(VcError::Unsupported("globals and init functions".into()));
    }
    let global_init = at(&program.funcs, program.global_init.0, "FuncId")?;
    if !global_init.body.is_empty() {
        return Err(VcError::Unsupported("non-empty global_init".into()));
    }

    let mut terms = TermTable::new();
    let true_term = term::intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
    let false_term = term::intern(&mut terms, TermOp::Bool(false), Ty::Bool, vec![]);

    let mut exec = Executor {
        program,
        storage: Storage::default(),
        applied_contracts: Default::default(),
        boxes: Vec::new(),
        deferred: HashMap::new(),
        tag_cache: HashMap::new(),
        spec,
        harness: spec.harness,
        terms,
        raws: Vec::new(),
        assumptions: Vec::new(),
        obligations: Vec::new(),
        call_counts: HashMap::new(),
        opaque: spec
            .opaque
            .iter()
            .map(|n| (n.as_str(), CallMode::Opaque))
            .chain(
                spec.opaque_function
                    .iter()
                    .map(|n| (n.as_str(), CallMode::Function)),
            )
            .collect(),
        seen_assumptions: HashSet::new(),
        seen_implementors: HashSet::new(),
        model_values: Vec::new(),
        call_assumptions: Vec::new(),
        choose_count: 0,
        explicit_panic: false_term,
        true_term,
        false_term,
    };

    let (results, _) = exec.run_func(spec.harness, Vec::new(), true_term, None)?;
    if !results.is_empty() {
        return Err(VcError::InvalidIr(format!(
            "harness {} must not return values",
            spec.id
        )));
    }

    for id in spec.contracts.keys() {
        let name = at(&program.contract_targets, id.0, "ContractId")?;
        if !exec.applied_contracts.contains_key(id) {
            return Err(VcError::InvalidIr(format!(
                "spec {} contracts[{name}]: no predicate applied at an abstract call",
                spec.id
            )));
        }
    }

    Ok(VerificationConditions {
        applied_contracts: exec.applied_contracts,
        spec: spec.id.clone(),
        smt_defs: spec.smt_defs.iter().map(|d| d.text.clone()).collect(),
        model_values: exec.model_values,
        call_assumptions: exec.call_assumptions,
        terms: exec.terms,
        raws: exec.raws,
        assumptions: exec.assumptions,
        obligations: exec.obligations,
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum CallLocation<'a> {
    Source(&'a str, u32, u32),
    Spec(&'a str, &'a str),
    Statement(FuncId, ir::StmtId),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallMode {
    Opaque,
    Function,
    Summary { exceeded_limit: usize },
    Extern,
    Cutoff,
}
impl CallMode {
    fn name(self) -> &'static str {
        match self {
            Self::Opaque => "opaque",
            Self::Function => "opaque_function",
            Self::Summary { .. } => "interface_summary",
            Self::Extern => "extern",
            Self::Cutoff => "recursion_cutoff",
        }
    }
}
#[derive(Clone)]
struct CreationContext<'a> {
    origin: Origin,
    call: Option<(CallMode, &'a str)>,
}

struct ValueGenerator<'e, 'a> {
    exec: &'e mut Executor<'a>,
    context: &'e CreationContext<'a>,
}

enum Choice<'b> {
    Declaration,
    Payload,
    Component,
    AbstractResult,
    FunctionResult {
        symbol: String,
        inputs: &'b [TermId],
    },
}

/// Field path of the first pointer below the top level of a payload type, e.g. `Holder.P`.
/// The heap model has no symbolic object for it, so defaulting it to nil would be unsound.
fn nested_pointer_path(program: &Program, id: TypeId) -> Result<Option<String>, VcError> {
    fn walk(program: &Program, id: TypeId, path: &str) -> Result<Option<String>, VcError> {
        match underlying(program, id)? {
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
    let elem = match underlying(program, id)? {
        Type::Pointer { elem } => *elem,
        _ => id,
    };
    let label = type_label(program, elem);
    match underlying(program, elem)? {
        // The pointee of a pointer payload is itself a pointer, e.g. `**Low`.
        Type::Pointer { .. } => Ok(Some(label)),
        Type::Struct { fields } => {
            for f in fields {
                if let Some(p) = walk(program, f.ty, &format!("{label}.{}", f.name))? {
                    return Ok(Some(p));
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn type_label(program: &Program, id: TypeId) -> String {
    if let Some(label) = program.type_labels.get(&id) {
        return label.clone();
    }
    match program.types.get(id.0 as usize) {
        Some(Type::Named { name, .. }) => name.clone(),
        _ => format!("type#{}", id.0),
    }
}

// Dispatch bodies are shared, but inline-depth accounting follows source call sites.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ActiveCall {
    Function(FuncId),
    Dispatch(FuncId, ir::StmtId),
}

struct DeferredPayload<'a> {
    creation: CreationContext<'a>,
    witness: Option<(String, TermId)>,
}

struct Executor<'a> {
    applied_contracts: std::collections::BTreeMap<ir::ContractId, Vec<(TermId, TermId)>>,
    boxes: Vec<HashMap<TypeId, Val>>,
    deferred: HashMap<usize, DeferredPayload<'a>>,
    tag_cache: HashMap<(TermId, TypeId), TermId>,
    program: &'a Program,
    spec: &'a ir::Spec,
    storage: Storage,
    /// Assume, Raw and Assert statements are only valid in this function.
    harness: FuncId,
    terms: TermTable,
    raws: Vec<RawSmt>,
    assumptions: Vec<Assumption>,
    obligations: Vec<Obligation>,
    call_counts: HashMap<ActiveCall, usize>,
    opaque: HashMap<&'a str, CallMode>,
    seen_assumptions: HashSet<(CallLocation<'a>, &'static str, &'a str, Option<&'a str>)>,
    seen_implementors: HashSet<(TypeId, Option<ir::Span>, Option<ir::SpecPath>)>,
    model_values: Vec<crate::ModelValue>,
    call_assumptions: Vec<CallAssumption>,
    choose_count: u32,
    explicit_panic: TermId,
    true_term: TermId,
    false_term: TermId,
}

impl ValueGenerator<'_, '_> {
    fn choose(&mut self, id: TypeId, choice: Choice) -> Result<Val, VcError> {
        let value = match choice {
            Choice::FunctionResult { symbol, inputs } => {
                self.exec
                    .function_result(id, &self.context.origin, &symbol, inputs)
            }
            _ => self.fresh(id, choice),
        };
        match (value, self.context.call) {
            (Err(VcError::Unsupported(reason)), Some((mode, name))) => {
                Err(VcError::Unsupported(format!(
                    "{}: {} {name}: {reason}",
                    self.context.origin.location(&self.exec.program.files),
                    mode.name()
                )))
            }
            (other, _) => other,
        }
    }

    fn fresh(&mut self, id: TypeId, choice: Choice) -> Result<Val, VcError> {
        let origin = &self.context.origin;
        let nested_pointer = match choice {
            Choice::Payload => nested_pointer_path(self.exec.program, id)?,
            _ => None,
        };
        let source_ty = underlying(self.exec.program, id)?;
        match source_ty {
            Type::Interface {
                open, implementors, ..
            } => {
                let tag = if *open {
                    let tag = self.exec.choice(Ty::MathInt);
                    let zero = self.exec.math_int(0);
                    let nil = self.exec.fold_op(TermOp::Eq, Ty::Bool, vec![tag, zero]);
                    let valid = self.exec.tag_matches(tag, id)?;
                    let allowed = self.exec.or(nil, valid);
                    let nonnegative = self.exec.intern(TermOp::Le, Ty::Bool, vec![zero, tag]);
                    let domain = self.exec.and(nonnegative, allowed);
                    self.exec.assumptions.push(Assumption {
                        term: domain,
                        origin: origin.clone(),
                    });
                    tag
                } else {
                    self.exec.record_implementors(id, origin)?;
                    let mut tag = self.exec.math_int(0);
                    for t in implementors {
                        let selected = self.exec.choice(Ty::Bool);
                        let literal = self.exec.math_int(t.0 + 1);
                        tag = self.exec.ite(selected, literal, tag);
                    }
                    tag
                };
                self.exec.deferred.insert(
                    self.exec.boxes.len(),
                    DeferredPayload {
                        creation: self.context.clone(),
                        witness: None,
                    },
                );
                self.exec.boxes.push(HashMap::new());
                return Ok(Val::Iface {
                    tag,
                    payload: self.exec.math_int(self.exec.boxes.len()),
                });
            }
            Type::Pointer { .. } if self.context.call.is_some() => {
                return Err(VcError::Unsupported("symbolic pointer result".into()));
            }
            Type::Struct { .. } | Type::Pointer { .. } if let Some(path) = nested_pointer => {
                let created = match self.context.call {
                    Some(_) => String::new(),
                    None => format!(" created at {}", origin.location(&self.exec.program.files)),
                };
                return Err(VcError::Unsupported(format!(
                    "symbolic interface payload{created} has unsupported pointer at {path}"
                )));
            }
            Type::Struct { fields } => {
                return Ok(Val::Struct(
                    fields
                        .iter()
                        .map(|f| self.fresh(f.ty, Choice::Component))
                        .collect::<Result<_, _>>()?,
                ));
            }
            Type::Pointer { .. } if matches!(choice, Choice::Declaration) => {
                return Err(VcError::Unsupported("symbolic pointer".into()));
            }
            Type::Pointer { elem } if matches!(choice, Choice::Payload) => {
                let data = self.fresh(*elem, Choice::Component)?;
                self.exec.storage.objects.push(Object {
                    ty: *elem,
                    data: ObjectData::Owned(data),
                });
                let mut ptr = self.exec.math_int(0);
                for j in 0..self.exec.storage.objects.len() {
                    if self.exec.storage.objects[j].ty == *elem {
                        let select = self.exec.choice(Ty::Bool);
                        let obj = self.exec.math_int(j + 1);
                        ptr = self.exec.ite(select, obj, ptr);
                    }
                }
                return Ok(Val::Ptr(ptr));
            }
            Type::Slice { .. }
                if matches!(choice, Choice::Component) && self.context.call.is_none() =>
            {
                return self.exec.zero_val(id);
            }
            Type::Pointer { .. } => return self.exec.zero_val(id),
            _ => (),
        }
        let dst_ty = convert_type(self.exec.program, id)?;
        // TODO: let the encoder name free symbols from TermOp::Var ids so vcgen and
        // smtenc stop sharing a string namespace by convention.
        // Leading '$' avoids collisions with Go identifiers and pre_*/post_* raw bindings.
        let var_tid = self.exec.choice(dst_ty);

        self.exec.domain_value(id, origin.clone(), var_tid)
    }
}

impl<'a> Executor<'a> {
    fn intern(&mut self, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
        term::intern(&mut self.terms, op, ty, args)
    }

    fn math_int(&mut self, n: impl Into<BigInt>) -> TermId {
        self.intern(TermOp::Int(n.into()), Ty::MathInt, vec![])
    }

    fn bool_term(&self, b: bool) -> TermId {
        if b { self.true_term } else { self.false_term }
    }

    /// Combines `term` with the path condition by `op`, or returns it on the trivial path.
    fn under_path(&mut self, op: TermOp, path: TermId, term: TermId) -> TermId {
        if path == self.true_term {
            term
        } else {
            self.intern(op, Ty::Bool, vec![path, term])
        }
    }

    /// Every TermId comes from `intern` on this table, so the index is in range.
    fn term_ty(&self, id: TermId) -> &Ty {
        &self.terms[id.0 as usize].ty
    }

    fn zero_val(&mut self, ty_id: TypeId) -> Result<Val, VcError> {
        let value = match underlying(self.program, ty_id)? {
            Type::Pointer { .. } => Val::Ptr(self.math_int(0)),
            Type::Interface { .. } => {
                let zero = self.math_int(0);
                Val::Iface {
                    tag: zero,
                    payload: zero,
                }
            }
            Type::Slice { .. } => Val::Slice(SliceHeader {
                backing: vec![],
                window: SliceWindow::Nil,
                cap: 0,
            }),
            Type::Struct { fields } => Val::Struct(
                fields
                    .iter()
                    .map(|f| self.zero_val(f.ty))
                    .collect::<Result<_, _>>()?,
            ),
            Type::Array { elem, .. } => {
                let ty = convert_type(self.program, ty_id)?;
                let Val::Scalar(zero) = self.zero_val(*elem)? else {
                    return Err(VcError::Unsupported("non-scalar array element".into()));
                };
                Val::Array(self.intern(TermOp::ConstArray, ty, vec![zero]))
            }
            Type::Bool => Val::Scalar(self.false_term),
            Type::String => {
                Val::Scalar(self.intern(TermOp::StringLiteral(String::new()), Ty::Str, vec![]))
            }
            source => {
                let ty = scalar_type(source, ty_id)?;
                let op = match &ty {
                    Ty::Sort(name) => TermOp::Var(format!("$nil_{name}")),
                    _ => TermOp::Int(BigInt::ZERO),
                };
                Val::Scalar(self.intern(op, ty, vec![]))
            }
        };
        Ok(value)
    }

    fn run_func(
        &mut self,
        func_id: FuncId,
        args: Vec<Val>,
        path: TermId,
        dispatch_site: Option<(FuncId, &ir::Origin)>,
    ) -> Result<(Vec<Val>, TermId), VcError> {
        let program = self.program;
        let func = at(&program.funcs, func_id.0, "FuncId")?;
        if args.len() != func.params.len() {
            return Err(VcError::InvalidIr(format!(
                "call to {}: got {} args, expected {}",
                func.name,
                args.len(),
                func.params.len()
            )));
        }

        let mut locals = func
            .locals
            .iter()
            .map(|loc| self.zero_val(loc.ty))
            .collect::<Result<Vec<_>, _>>()?;
        for (&param_id, arg) in func.params.iter().zip(args) {
            *at_mut(&mut locals, param_id.0, "param LocalId")? = arg;
        }

        let mut addresses = std::collections::HashMap::new();
        fn allocate(
            block: &[Stmt],
            locals: &[Val],
            func: &Func,
            addresses: &mut std::collections::HashMap<ir::LocalId, usize>,
            storage: &mut Storage,
        ) -> Result<(), VcError> {
            for stmt in block {
                match stmt {
                    Stmt::AddrOf { src, .. } => {
                        let Place::Local { local } = src.root() else {
                            continue;
                        };
                        let value = at(locals, local.0, "local")?;
                        addresses.entry(*local).or_insert_with(|| {
                            storage.objects.push(Object {
                                ty: func.locals[local.0 as usize].ty,
                                data: ObjectData::Owned(value.clone()),
                            });
                            storage.objects.len() - 1
                        });
                    }
                    Stmt::If { then, els, .. } => {
                        allocate(then, locals, func, addresses, storage)?;
                        allocate(els, locals, func, addresses, storage)?;
                    }
                    Stmt::Loop {
                        head, body, post, ..
                    } => {
                        for block in [head, body, post] {
                            allocate(block, locals, func, addresses, storage)?;
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
        allocate(&func.body, &locals, func, &mut addresses, &mut self.storage)?;
        let mut frame = Frame {
            addresses,
            func: func_id,
            dispatch_span: dispatch_site.and_then(|(_, o)| o.span),
            locals,
            values: vec![None; func.values.len()],
            defined_values: Vec::new(),
            slice_backings: HashMap::new(),
            path,
            returned: self.false_term,
            panicked: self.false_term,
            broke: self.false_term,
            continued: self.false_term,
            jumped: vec![None; func.labels as usize],
            results: Vec::new(),
        };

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
            return Err(VcError::InvalidIr(format!(
                "unresolved jump in {}",
                func.name
            )));
        }

        if !func.results.is_empty()
            && falls_through(&func.body, true, &mut std::collections::HashSet::new())
        {
            return Err(VcError::InvalidIr(format!(
                "function {} finished without returning",
                func.name
            )));
        }
        if frame.results.is_empty() {
            for ty in &func.results {
                frame.results.push(self.zero_val(*ty)?);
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
            if frame.returned == self.true_term {
                break;
            }
            self.exec_stmt(func, frame, stmt)?;
        }
        Ok(())
    }

    fn exec_stmt(&mut self, func: &Func, frame: &mut Frame, stmt: &'a Stmt) -> Result<(), VcError> {
        let active = self.active(frame);
        if let Stmt::Label { target, .. } = stmt {
            *at_mut(&mut frame.jumped, target.0, "LabelId")? = None;
            return Ok(());
        }
        if active == self.false_term && frame.func != self.harness {
            return Ok(());
        }
        let harness_only = matches!(
            stmt,
            Stmt::Raw { .. } | Stmt::Assume { .. } | Stmt::Assert { .. }
        );
        if harness_only && frame.func != self.harness {
            return Err(VcError::InvalidIr(format!(
                "{} statement outside harness",
                stmt_name(stmt)
            )));
        }
        match stmt {
            Stmt::Assign {
                dst,
                src,
                decl_init,
                ..
            } => {
                let val = self.eval_operand(frame, src)?;
                if frame.func == self.harness
                    && *decl_init
                    && let Place::Local { local } = dst
                {
                    let decl = at(&func.locals, local.0, "LocalId")?;
                    let label = format!("pre_{}", decl.name);
                    match (&val, underlying(self.program, decl.ty)?) {
                        (Val::Ptr(ptr), Type::Pointer { elem }) => {
                            let value = self.deref(*ptr, *elem)?;
                            let label = if matches!(value, Val::Struct(_)) {
                                label
                            } else {
                                format!("*{label}")
                            };
                            self.record_value(&label, "", active, *elem, &value)?;
                        }
                        (Val::Struct(_) | Val::Iface { .. }, _) => {
                            self.record_value(&label, "", active, decl.ty, &val)?
                        }
                        _ => {}
                    }
                }
                let old = self.read_place(frame, dst)?;
                let val = self.mux(active, &val, &old)?;
                self.write_place(frame, dst, val)
            }
            Stmt::AddrOf { dst, src, .. } => {
                let mut id = self.math_int(0);
                for (i, guard) in self.place_objects(frame, src)? {
                    let obj = self.math_int(i + 1);
                    id = self.ite(guard, obj, id)
                }
                self.set_value(frame, *dst, Val::Ptr(id))
            }
            Stmt::New { dst, ty, .. } => {
                let value = self.zero_val(*ty)?;
                self.storage.objects.push(Object {
                    ty: *ty,
                    data: ObjectData::Owned(value),
                });
                let id = self.intern(
                    TermOp::Int(self.storage.objects.len().into()),
                    Ty::MathInt,
                    vec![],
                );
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
                let [ptr, lo, hi] = args.as_slice() else {
                    return Err(VcError::InvalidIr("array slice arity".into()));
                };
                let (id, ty) = self.pointer(frame, ptr)?;
                let Type::Array { len: cap, .. } = underlying(self.program, ty)? else {
                    return Err(VcError::InvalidIr("array slice base".into()));
                };
                let off = self.eval_scalar(frame, lo)?;
                let hi = self.eval_scalar(frame, hi)?;
                let start = self.slice_bound(off)?;
                let end = self.slice_bound(hi)?;
                if start > end || end > *cap {
                    return Err(VcError::InvalidIr(
                        "invalid constant array slice bounds".into(),
                    ));
                }
                let cap = *cap - start;
                let slice = SliceHeader {
                    backing: self.object_candidates(id, ty)?,
                    window: SliceWindow::Elements {
                        offset: start,
                        len: end - start,
                    },
                    cap,
                };
                self.set_value(frame, *dst, Val::Slice(slice))
            }
            Stmt::Call {
                callee, args, dsts, ..
            } if callee.kind == CalleeKind::Builtin && callee.name == "copy" => {
                let ([d, s], [result]) = (args.as_slice(), dsts.as_slice()) else {
                    return Err(VcError::InvalidIr("copy arity".into()));
                };
                let (Val::Slice(dst), Val::Slice(src)) =
                    (self.eval_operand(frame, d)?, self.eval_operand(frame, s)?)
                else {
                    return Err(VcError::InvalidIr("copy requires slices".into()));
                };
                let count = self.copy_arrays(&dst, &src, active)?;
                let ty = convert_type(self.program, *at(&func.values, result.0, "ValueId")?)?;
                let n = self.intern(TermOp::Int(count.into()), ty, vec![]);
                self.set_value(frame, *result, Val::Scalar(n))
            }
            Stmt::Eval {
                dst,
                op: Op::Panicked,
                ..
            } => {
                if frame.func != self.harness {
                    return Err(VcError::InvalidIr("panicked outside harness".into()));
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
                    return Err(VcError::InvalidIr("type assertion arity".into()));
                };
                let Val::Iface { tag, payload } = self.eval_operand(frame, receiver)? else {
                    return Err(VcError::InvalidIr("expected interface".into()));
                };
                // A cached match can be reused at several source locations.
                self.record_implementors(*ty, &to_origin(frame, origin))?;
                let matches = self.tag_matches(tag, *ty)?;
                let value = if *op == Op::TypeIs {
                    Val::Scalar(matches)
                } else {
                    let zero = self.zero_val(*ty)?;
                    if matches == self.false_term {
                        zero
                    } else {
                        let value = if matches!(zero, Val::Iface { .. }) {
                            Val::Iface { tag, payload }
                        } else {
                            self.unbox(payload, *ty)?
                        };
                        self.mux(matches, &value, &zero)?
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
            } if matches!(underlying(self.program, *ty)?, Type::Interface { .. }) => {
                let [arg] = args.as_slice() else {
                    let site = to_origin(frame, origin).location(&self.program.files);
                    return Err(VcError::InvalidIr(format!(
                        "{site}: interface convert expects one operand, got {}",
                        args.len()
                    )));
                };
                let value = self.eval_operand(frame, arg)?;
                let value = if matches!(value, Val::Iface { .. }) {
                    value
                } else {
                    let source = self.operand_type(frame, arg)?;
                    self.boxes.push(HashMap::from([(source, value)]));
                    Val::Iface {
                        tag: self.math_int(source.0 + 1),
                        payload: self.math_int(self.boxes.len()),
                    }
                };
                self.set_value(frame, *dst, value)
            }
            Stmt::Eval {
                dst, op, args, ty, ..
            } => {
                let res_ty = convert_type(self.program, *ty)?;
                let term_args = args
                    .iter()
                    .map(|arg| self.eval_scalar(frame, arg))
                    .collect::<Result<Vec<_>, _>>()?;
                let tid = if matches!(op, Op::Eq | Op::Ne)
                    && term_args.len() == 2
                    && matches!(self.term_ty(term_args[0]), Ty::Array { .. })
                {
                    let id = self.operand_type(frame, &args[0])?;
                    let Type::Array { len, .. } = underlying(self.program, id)? else {
                        return Err(VcError::InvalidIr("array comparison".into()));
                    };
                    // SMT arrays are total. Go equality only compares in-bounds elements.
                    let mut equal = self.true_term;
                    for i in 0..*len {
                        let index = self.math_int(i);
                        let a = self.array_op(TermOp::Select, &[term_args[0], index])?;
                        let b = self.array_op(TermOp::Select, &[term_args[1], index])?;
                        let same = self.fold_op(TermOp::Eq, Ty::Bool, vec![a, b]);
                        equal = self.and(equal, same);
                    }
                    if *op == Op::Eq {
                        equal
                    } else {
                        self.not(equal)
                    }
                } else {
                    self.eval_op(*op, res_ty, term_args)?
                };
                self.set_value(frame, *dst, Val::Scalar(tid))
            }

            Stmt::Call {
                dsts,
                callee,
                args,
                origin,
            } => {
                if callee.kind == CalleeKind::Intrinsic {
                    let operands = args
                        .iter()
                        .map(|a| self.eval_scalar(frame, a))
                        .collect::<Result<Vec<_>, _>>()?;
                    let values = self.bits(&callee.name, &operands, frame, origin, active)?;
                    if values.len() != dsts.len() {
                        return Err(VcError::InvalidIr("intrinsic result arity".into()));
                    }
                    for (dst, v) in dsts.iter().zip(values) {
                        self.set_value(frame, *dst, Val::Scalar(v))?;
                    }
                    return Ok(());
                }
                let mut exceeded_limit = 0;
                if callee.kind == CalleeKind::Iface {
                    let Type::Interface {
                        methods,
                        exceeded_limit: limit,
                        ..
                    } = underlying(self.program, callee.iface)?
                    else {
                        return Err(VcError::InvalidIr("expected interface receiver".into()));
                    };
                    let index = callee
                        .method
                        .ok_or_else(|| VcError::InvalidIr("missing interface method".into()))?;
                    let method = methods
                        .iter()
                        .find(|m| m.index == index)
                        .ok_or_else(|| VcError::InvalidIr("unknown interface method".into()))?;
                    if args.len() != method.params.len() + 1 || dsts.len() != method.results.len() {
                        return Err(VcError::InvalidIr("interface method arity".into()));
                    }
                    exceeded_limit = *limit;
                }
                let boundary = match callee.kind {
                    CalleeKind::Iface if callee.func.0 == 0 => Some((
                        CallMode::Summary { exceeded_limit },
                        callee.name.as_str(),
                        callee.contract,
                    )),
                    CalleeKind::Extern => {
                        Some((CallMode::Extern, callee.name.as_str(), callee.contract))
                    }
                    CalleeKind::Func => {
                        let target = at(&self.program.funcs, callee.func.0, "FuncId")?;
                        if let Some(&mode) = self.opaque.get(target.name.as_str()) {
                            Some((mode, target.name.as_str(), target.contract))
                        } else if self
                            .call_counts
                            .get(&ActiveCall::Function(callee.func))
                            .copied()
                            .unwrap_or(0)
                            > self.spec.recursion_depth.unwrap_or(2)
                        {
                            Some((CallMode::Cutoff, target.name.as_str(), target.contract))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some((kind, name, contract)) = boundary {
                    return self.abstract_call(
                        frame,
                        args,
                        dsts,
                        (kind, name, callee.func, contract),
                        origin,
                        active,
                    );
                }
                if !matches!(callee.kind, CalleeKind::Func | CalleeKind::Iface) {
                    return Err(VcError::Unsupported(format!(
                        "callee kind {:?}",
                        callee.kind
                    )));
                }
                // The harness calls the first source function at depth zero.
                if self.call_counts.len() > MAX_INLINE_DEPTH + 1 {
                    let location = if let Some(span) = frame.dispatch_span.or(origin.span) {
                        let file = at(&self.program.files, span.file.0, "file")?;
                        format!("{}:{}:{}", file.path, span.line, span.col)
                    } else {
                        func.name.clone()
                    };
                    return Err(VcError::Unsupported(format!(
                        "{location}: maximum inline depth {MAX_INLINE_DEPTH} exceeded"
                    )));
                }
                let arg_vals = args
                    .iter()
                    .map(|arg| self.eval_operand(frame, arg))
                    .collect::<Result<Vec<_>, _>>()?;
                let (results, panicked) = self.run_func(
                    callee.func,
                    arg_vals,
                    active,
                    (callee.kind == CalleeKind::Iface).then_some((frame.func, origin)),
                )?;
                frame.panicked = self.or(frame.panicked, panicked);
                if results.len() != dsts.len() {
                    return Err(VcError::InvalidIr(format!(
                        "call returned {} values into {} destinations",
                        results.len(),
                        dsts.len()
                    )));
                }
                let mut results = results.into_iter();
                self.bind_results(frame, dsts, active, |_, _| Ok(results.next().unwrap()))
            }

            Stmt::Choose {
                origin,
                dst,
                max_cap,
            } => {
                if *max_cap != 0 {
                    return Err(VcError::Unsupported("Choose max_cap for slices".into()));
                }
                let id = *at(&func.values, dst.0, "ValueId")?;
                let source_ty = underlying(self.program, id)?;
                if frame.func != self.harness && !matches!(source_ty, Type::Bool) {
                    return Err(VcError::InvalidIr(
                        "non-boolean choice outside harness".into(),
                    ));
                }
                let context = CreationContext {
                    origin: to_origin(frame, origin),
                    call: None,
                };
                let val = self.creating(&context).choose(id, Choice::Declaration)?;
                self.set_value(frame, *dst, val)
            }

            Stmt::Raw {
                origin,
                dst,
                text,
                binds,
            } => {
                let dst_ty = convert_type(self.program, *at(&func.values, dst.0, "ValueId")?)?;
                let bind_terms = binds
                    .iter()
                    .map(|b| self.binding(frame, &b.val, &b.name))
                    .collect::<Result<Vec<_>, _>>()?;

                let raw_id = RawId(self.raws.len() as u32);
                let typed_binds = binds
                    .iter()
                    .map(|b| {
                        Ok(RawBind {
                            ty: Some(self.operand_type(frame, &b.val)?),
                            name: b.name.clone(),
                            role: b.role,
                            referenced: b.referenced,
                        })
                    })
                    .collect::<Result<Vec<_>, VcError>>()?;
                self.raws.push(RawSmt {
                    text: text.clone(),
                    binds: typed_binds,
                    origin: to_origin(frame, origin),
                });
                let tid = self.intern(TermOp::Raw(raw_id), dst_ty, bind_terms);
                self.set_value(frame, *dst, Val::Scalar(tid))
            }

            Stmt::Assume { origin, cond } => {
                let term = self.eval_scalar(frame, cond)?;
                if *self.term_ty(term) != Ty::Bool {
                    return Err(VcError::InvalidIr("Assume condition is not Bool".into()));
                }
                let term = self.under_path(TermOp::Implies, active, term);
                self.assumptions.push(Assumption {
                    term,
                    origin: to_origin(frame, origin),
                });
                Ok(())
            }

            Stmt::Trap { origin, trap, cond } => {
                let cond_tid = self.eval_scalar(frame, cond)?;
                if *self.term_ty(cond_tid) != Ty::Bool {
                    return Err(VcError::InvalidIr("Trap condition is not Bool".into()));
                }
                self.trap(frame, origin, active, *trap, cond_tid);
                Ok(())
            }

            Stmt::Assert { origin, cond } => {
                let pred = self.eval_scalar(frame, cond)?;
                if *self.term_ty(pred) != Ty::Bool {
                    return Err(VcError::InvalidIr("Assert condition is not Bool".into()));
                }
                let active = if self.spec.allow_panic {
                    self.or(active, self.explicit_panic)
                } else {
                    active
                };
                self.obligations.push(Obligation {
                    kind: ObligationKind::Postcondition,
                    guard: active,
                    predicate: pred,
                    origin: to_origin(frame, origin),
                });
                Ok(())
            }

            Stmt::Return { vals, .. } => {
                if vals.len() != func.results.len() {
                    return Err(VcError::InvalidIr(format!(
                        "return arity {} does not match {}",
                        vals.len(),
                        func.results.len()
                    )));
                }
                let mut results = Vec::new();
                for (i, v) in vals.iter().enumerate() {
                    let val = self.eval_operand(frame, v)?;
                    results.push(match frame.results.get(i) {
                        Some(old) => self.mux(active, &val, old)?,
                        None => val,
                    });
                }
                frame.results = results;
                frame.returned = self.or(frame.returned, active);
                Ok(())
            }
            Stmt::If {
                cond, then, els, ..
            } => {
                let c = self.eval_scalar(frame, cond)?;
                if self.term_ty(c) != &Ty::Bool {
                    return Err(VcError::InvalidIr("If condition must be Bool".into()));
                }
                if c == self.true_term || c == self.false_term {
                    return self.exec_block(
                        func,
                        frame,
                        if c == self.true_term { then } else { els },
                    );
                }
                let path = frame.path;
                let mut yes = frame.clone();
                let before = self.storage.objects.clone();
                yes.path = self.and(active, c);
                self.exec_block(func, &mut yes, then)?;
                // Restore existing objects and keep newly allocated IDs.
                let then_objects = self.storage.objects[..before.len()].to_vec();
                self.storage.objects[..before.len()].clone_from_slice(&before);
                let nc = self.not(c);
                frame.path = self.and(active, nc);
                self.exec_block(func, frame, els)?;
                frame.path = path;
                for (i, obj) in then_objects.iter().enumerate() {
                    if let ObjectData::Owned(value) = &obj.data {
                        let other = self.object_value(i)?.clone();
                        self.storage.objects[i].data =
                            ObjectData::Owned(self.mux(c, value, &other)?);
                    }
                }
                for (y, n) in yes.locals.iter().zip(&mut frame.locals) {
                    *n = self.mux(c, y, n)?;
                }
                for (y, n) in yes.values.into_iter().zip(&mut frame.values) {
                    *n = match (y, n.as_ref()) {
                        (Some(y), Some(v)) => Some(self.mux(c, &y, v)?),
                        _ => None,
                    };
                }
                for (id, backing) in &mut frame.slice_backings {
                    if let Some(other) = yes.slice_backings.get(id) {
                        *backing = self.ite(c, *other, *backing);
                    }
                }
                if frame.results.is_empty() {
                    frame.results = yes.results;
                } else {
                    for (y, n) in yes.results.iter().zip(&mut frame.results) {
                        *n = self.mux(c, y, n)?;
                    }
                }
                frame.panicked = self.ite(c, yes.panicked, frame.panicked);
                frame.returned = self.ite(c, yes.returned, frame.returned);
                frame.broke = self.ite(c, yes.broke, frame.broke);
                frame.continued = self.ite(c, yes.continued, frame.continued);
                for (y, n) in yes.jumped.into_iter().zip(&mut frame.jumped) {
                    if y.is_some() || n.is_some() {
                        *n = Some(self.ite(
                            c,
                            y.unwrap_or(self.false_term),
                            n.unwrap_or(self.false_term),
                        ));
                    }
                }
                Ok(())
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
                    if self.active(frame) == self.false_term {
                        break;
                    }

                    self.exec_block(func, frame, head)?;
                    let live = self.active(frame);
                    if live == self.false_term {
                        break;
                    }
                    let c = self.eval_scalar(frame, cond)?;
                    frame.path = self.and(live, c);
                    if iteration == fuel {
                        let predicate = self.not(c);
                        self.obligations.push(Obligation {
                            kind: ObligationKind::LoopExhaustion,
                            guard: live,
                            predicate,
                            origin: to_origin(frame, origin),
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
                frame.broke = self.or(frame.broke, active);
                Ok(())
            }
            Stmt::Continue { .. } => {
                frame.continued = self.or(frame.continued, active);
                Ok(())
            }
            Stmt::Jump { target, .. } => {
                let slot = at_mut(&mut frame.jumped, target.0, "LabelId")?;
                *slot = Some(self.or(slot.unwrap_or(self.false_term), active));
                Ok(())
            }

            other => Err(VcError::Unsupported(format!(
                "statement {}",
                stmt_name(other)
            ))),
        }
    }

    fn slice_bound(&self, id: TermId) -> Result<u64, VcError> {
        match &self.terms[id.0 as usize].op {
            TermOp::Int(n) => {
                u64::try_from(n).map_err(|_| VcError::InvalidIr("invalid slice bound".into()))
            }
            _ => Err(VcError::Unsupported("nonconstant slice bound".into())),
        }
    }

    fn array_op(&mut self, op: TermOp, args: &[TermId]) -> Result<TermId, VcError> {
        let array = self.term_ty(args[0]);
        let ty = if op == TermOp::Select {
            let Ty::Array { elem, .. } = array else {
                return Err(VcError::InvalidIr("expected array term".into()));
            };
            elem.as_ref()
        } else {
            array
        };
        if let Some(i) = self.terms.get_index_of(&(&op, ty, args)) {
            return Ok(TermId(i as u32));
        }
        Ok(self.intern(op, ty.clone(), args.to_vec()))
    }

    fn backing_array(&self, i: usize) -> Result<TermId, VcError> {
        match self.object_value(i)? {
            Val::Array(arr) => Ok(*arr),
            _ => Err(VcError::InvalidIr("slice backing must be array".into())),
        }
    }

    fn copy_arrays(
        &mut self,
        dst: &SliceHeader,
        src: &SliceHeader,
        active: TermId,
    ) -> Result<u64, VcError> {
        let (from, src_len) = src.window.offset_and_len();
        let (to, dst_len) = dst.window.offset_and_len();
        let n = src_len.min(dst_len);
        // Snapshot every source before writing an overlapping destination.
        let mut snapshot = None;
        for &(i, c) in &src.backing {
            let arr = self.backing_array(i)?;
            snapshot = Some(snapshot.map_or(arr, |other| self.ite(c, arr, other)));
        }
        if let Some(src) = snapshot {
            let mut elements = Vec::new();
            for j in 0..n {
                let x = self.math_int(from + j);
                let y = self.math_int(to + j);
                elements.push((y, self.array_op(TermOp::Select, &[src, x])?));
            }
            for &(i, c) in &dst.backing {
                let old = self.backing_array(i)?;
                let mut arr = old;
                for &(index, value) in &elements {
                    arr = self.array_op(TermOp::Store, &[arr, index, value])?;
                }
                let guard = self.and(c, active);
                let updated = Val::Array(self.ite(guard, arr, old));
                *self.object_value_mut(i)? = updated;
            }
        }
        Ok(n)
    }

    fn bind_results(
        &mut self,
        frame: &mut Frame,
        dsts: &[ir::ValueId],
        active: TermId,
        mut result: impl FnMut(&mut Self, TypeId) -> Result<Val, VcError>,
    ) -> Result<(), VcError> {
        let func = at(&self.program.funcs, frame.func.0, "FuncId")?;
        for &dst in dsts {
            let ty = *at(&func.values, dst.0, "ValueId")?;
            let value = if active == self.false_term {
                self.zero_val(ty)?
            } else {
                let value = result(self, ty)?;
                if self.spec.allow_panic
                    && frame.func == self.harness
                    && frame.panicked != self.false_term
                {
                    let zero = self.zero_val(ty)?;
                    self.mux(frame.panicked, &zero, &value)?
                } else {
                    value
                }
            };
            self.set_value(frame, dst, value)?;
        }
        Ok(())
    }

    fn abstract_call(
        &mut self,
        frame: &mut Frame,
        args: &[Operand],
        dsts: &[ir::ValueId],
        (mode, name, target, contract): (CallMode, &'a str, FuncId, Option<ir::ContractId>),
        origin: &'a ir::Origin,
        active: TermId,
    ) -> Result<(), VcError> {
        let site = to_origin(frame, origin);
        let kind = mode.name();
        let suffix = format!(" at {}", site.location(&self.program.files));
        let inputs = if mode == CallMode::Function && active != self.false_term {
            let mut inputs = Vec::new();
            for arg in args {
                let ty = self.operand_type(frame, arg)?;
                let val = self.eval_operand(frame, arg)?;
                self.struct_leaves(ty, &val, &mut inputs, Some(&mut Vec::new()))
                    .map_err(|e| {
                        VcError::Unsupported(format!(
                            "{}: {kind} {name}: {e}",
                            site.location(&self.program.files)
                        ))
                    })?;
            }
            Some(inputs)
        } else {
            None
        };
        let creation = CreationContext {
            origin: site.clone(),
            call: Some((mode, name)),
        };
        let mut index = 0;
        self.bind_results(frame, dsts, active, |exec, id| {
            let choice = match &inputs {
                Some(inputs) => Choice::FunctionResult {
                    symbol: format!("$opaque.{}.{index}", target.0),
                    inputs,
                },
                None => Choice::AbstractResult,
            };
            let value = exec.creating(&creation).choose(id, choice)?;
            let label = format!("{kind} {name} result{index}");
            exec.record_value(&label, &suffix, active, id, &value)?;
            index += 1;
            Ok(value)
        })?;
        if active == self.false_term {
            return Ok(());
        }
        let location = if let Some(span) = frame.dispatch_span.or(origin.span) {
            let path = self
                .program
                .files
                .get(span.file.0 as usize)
                .map_or("<unknown>", |f| f.path.as_str());
            CallLocation::Source(path, span.line, span.col)
        } else if let Some(spec) = &origin.spec {
            CallLocation::Spec(&spec.spec, &spec.field)
        } else {
            CallLocation::Statement(frame.func, origin.stmt)
        };
        let limit = match mode {
            CallMode::Summary { exceeded_limit } if exceeded_limit > 0 => Some(exceeded_limit),
            _ => None,
        };
        self.record_call_assumption(location, kind, (name, contract), None, limit, &site);
        if let Some(id) = contract
            && let Some(predicates) = self.spec.contracts.get(&id)
        {
            let mut names = Vec::new();
            let mut terms = Vec::new();
            let symbols: HashSet<_> = predicates.iter().flat_map(|p| p.symbols.iter()).collect();
            let mut bind = |role, name: String, operand: &Operand| -> Result<(), VcError> {
                if symbols.contains(&name) {
                    terms.push(self.binding(frame, operand, &name)?);
                    names.push((role, name));
                }
                Ok(())
            };
            for (i, arg) in args.iter().enumerate() {
                bind(BindRole::Argument, format!("arg{i}"), arg)?;
            }
            for (i, dst) in dsts.iter().enumerate() {
                bind(
                    BindRole::Result,
                    format!("result{i}"),
                    &Operand::Value { id: *dst },
                )?;
            }
            for p in predicates {
                let raw = RawId(self.raws.len() as u32);
                self.raws.push(RawSmt {
                    text: p.text.clone(),
                    binds: names
                        .iter()
                        .map(|(role, name)| RawBind {
                            ty: None,
                            name: name.clone(),
                            role: *role,
                            referenced: p.symbols.contains(name),
                        })
                        .collect(),
                    origin: site.clone(),
                });
                let term = self.intern(TermOp::Raw(raw), Ty::Bool, terms.clone());
                let edges = self.applied_contracts.entry(id).or_default();
                edges.extend(
                    names
                        .iter()
                        .zip(&terms)
                        .filter_map(|((role, name), &result)| {
                            (*role == BindRole::Result && p.symbols.contains(name))
                                .then_some((result, term))
                        }),
                );
                let term = self.under_path(TermOp::Implies, active, term);
                self.assumptions.push(Assumption {
                    term,
                    origin: site.clone(),
                });
                self.record_call_assumption(
                    location,
                    "contract",
                    (name, Some(id)),
                    Some(&p.text),
                    None,
                    &site,
                );
            }
        }
        Ok(())
    }

    fn function_inputs(
        &mut self,
        ty: TypeId,
        ptr: TermId,
        elem: TypeId,
        inputs: &mut Vec<TermId>,
        path: &mut Vec<TypeId>,
    ) -> Result<(), VcError> {
        if path.contains(&ty) {
            return Err(VcError::Unsupported("recursive opaque input".into()));
        }
        path.push(ty);
        let value = self.deref(ptr, elem)?;
        self.struct_leaves(elem, &value, inputs, Some(path))?;
        path.pop();
        Ok(())
    }

    fn function_result(
        &mut self,
        ty: TypeId,
        site: &Origin,
        symbol: &str,
        inputs: &[TermId],
    ) -> Result<Val, VcError> {
        match underlying(self.program, ty)? {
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
                let term = self.intern(
                    TermOp::Apply(symbol.into()),
                    convert_type(self.program, ty)?,
                    inputs.to_vec(),
                );
                self.domain_value(ty, site.clone(), term)
            }
            _ => Err(VcError::Unsupported(
                "opaque function requires a scalar, array or struct result".into(),
            )),
        }
    }

    fn record_value(
        &mut self,
        label: &str,
        suffix: &str,
        active: TermId,
        ty: TypeId,
        val: &Val,
    ) -> Result<(), VcError> {
        let mut name = format!("{label}{suffix}");
        let term = match val {
            Val::Struct(values) => {
                if let Type::Struct { fields } = underlying(self.program, ty)? {
                    for (field, value) in fields.iter().zip(values) {
                        self.record_value(
                            &format!("{label}.{}", field.name),
                            suffix,
                            active,
                            field.ty,
                            value,
                        )?;
                    }
                }
                return Ok(());
            }
            Val::Iface { tag, payload } => {
                if let TermOp::Int(id) = &self.terms[payload.0 as usize].op
                    && let Ok(n) = usize::try_from(id)
                    && let Some(b) = n.checked_sub(1).and_then(|i| self.deferred.get_mut(&i))
                {
                    b.witness = Some((name.clone(), active));
                }
                // The raw binding of an interface is its spec ordinal, not this Go type tag.
                name.push_str(" (type tag)");
                *tag
            }
            Val::Scalar(t) | Val::Array(t) | Val::Ptr(t) => *t,
            _ => return Ok(()),
        };
        if suffix.is_empty()
            && matches!(
                self.terms[term.0 as usize].op,
                TermOp::Int(_) | TermOp::Bool(_)
            )
        {
            return Ok(());
        }
        self.model_values.push(crate::ModelValue {
            name,
            term,
            active,
            ty,
        });
        Ok(())
    }

    /// A closed interface's candidate list is a premise of the verdict, so report it once per site.
    fn record_implementors(&mut self, ty: TypeId, site: &Origin) -> Result<(), VcError> {
        let Type::Interface {
            open: false,
            inferred,
            implementors,
            ..
        } = underlying(self.program, ty)?
        else {
            return Ok(());
        };
        // One report per source site, however many frames evaluate it.
        if !self
            .seen_implementors
            .insert((ty, site.span, site.spec.clone()))
        {
            return Ok(());
        }
        let candidates: Vec<_> = implementors
            .iter()
            .map(|&id| type_label(self.program, id))
            .collect();
        self.call_assumptions.push(CallAssumption {
            kind: if *inferred {
                "inferred_implementors"
            } else {
                "implementors"
            },
            target: crate::CallTarget::Named(type_label(self.program, ty)),
            origin: site.clone(),
            predicate: Some(candidates.join(", ")),
            implementor_limit: None,
        });
        Ok(())
    }

    fn record_call_assumption(
        &mut self,
        location: CallLocation<'a>,
        kind: &'static str,
        (name, contract): (&'a str, Option<ir::ContractId>),
        predicate: Option<&'a str>,
        implementor_limit: Option<usize>,
        site: &Origin,
    ) {
        if self
            .seen_assumptions
            .insert((location, kind, name, predicate))
        {
            self.call_assumptions.push(CallAssumption {
                kind,
                target: match contract {
                    Some(id) => crate::CallTarget::Contract(id),
                    None => crate::CallTarget::Named(name.into()),
                },
                origin: site.clone(),
                predicate: predicate.map(String::from),
                implementor_limit,
            });
        }
    }

    fn active(&mut self, frame: &Frame) -> TermId {
        let mut stopped = self.or(frame.returned, frame.panicked);
        stopped = self.or(stopped, frame.broke);
        stopped = self.or(stopped, frame.continued);
        for jump in frame.jumped.iter().flatten() {
            stopped = self.or(stopped, *jump);
        }
        let live = self.not(stopped);
        self.and(frame.path, live)
    }

    fn not(&mut self, a: TermId) -> TermId {
        match self.terms[a.0 as usize].op {
            TermOp::Bool(true) => self.false_term,
            TermOp::Bool(false) => self.true_term,
            TermOp::Not => self.terms[a.0 as usize].args[0],
            _ => self.intern(TermOp::Not, Ty::Bool, vec![a]),
        }
    }
    fn and(&mut self, a: TermId, b: TermId) -> TermId {
        if a == self.false_term || b == self.false_term {
            return self.false_term;
        }
        if a == self.true_term || a == b {
            return b;
        }
        if b == self.true_term {
            return a;
        }
        self.fold_op(TermOp::And, Ty::Bool, vec![a, b])
    }
    fn or(&mut self, a: TermId, b: TermId) -> TermId {
        if a == self.true_term || b == self.true_term {
            return self.true_term;
        }
        if a == self.false_term || a == b {
            return b;
        }
        if b == self.false_term {
            return a;
        }
        self.intern(TermOp::Or, Ty::Bool, vec![a, b])
    }
    fn ite(&mut self, c: TermId, y: TermId, n: TermId) -> TermId {
        if c == self.true_term || y == n {
            return y;
        }
        if c == self.false_term {
            return n;
        }
        if y == self.true_term && n == self.false_term {
            return c;
        }
        self.intern(TermOp::Ite, self.term_ty(y).clone(), vec![c, y, n])
    }
    fn mux(&mut self, c: TermId, y: &Val, n: &Val) -> Result<Val, VcError> {
        Ok(match (y, n) {
            (Val::Iface { tag: a, payload: b }, Val::Iface { tag: x, payload: y }) => Val::Iface {
                tag: self.ite(c, *a, *x),
                payload: self.ite(c, *b, *y),
            },
            (Val::Scalar(y), Val::Scalar(n)) => Val::Scalar(self.ite(c, *y, *n)),
            (Val::Ptr(y), Val::Ptr(n)) => Val::Ptr(self.ite(c, *y, *n)),
            (Val::Struct(y), Val::Struct(n)) if y.len() == n.len() => Val::Struct(
                y.iter()
                    .zip(n)
                    .map(|(a, b)| self.mux(c, a, b))
                    .collect::<Result<_, _>>()?,
            ),
            (Val::Slice(_), Val::Slice(_)) if c == self.true_term || y == n => y.clone(),
            (Val::Slice(_), Val::Slice(_)) if c == self.false_term => n.clone(),
            (Val::Slice(_), Val::Slice(_)) => {
                return Err(VcError::Unsupported(
                    "cannot merge distinct slices on a symbolic branch".into(),
                ));
            }
            (Val::Array(y), Val::Array(n)) => Val::Array(self.ite(c, *y, *n)),
            _ => return Err(VcError::Unsupported("branch value type".into())),
        })
    }

    fn tag_matches(&mut self, tag: TermId, ty: TypeId) -> Result<TermId, VcError> {
        if let Some(term) = self.tag_cache.get(&(tag, ty)) {
            return Ok(*term);
        }
        let term = self.compute_tag_match(tag, ty)?;
        self.tag_cache.insert((tag, ty), term);
        Ok(term)
    }
    fn compute_tag_match(&mut self, tag: TermId, ty: TypeId) -> Result<TermId, VcError> {
        if let Type::Interface {
            implementors,
            method_count,
            open,
            ..
        } = underlying(self.program, ty)?
        {
            if *method_count == 0 && *open {
                let zero = self.math_int(0);
                let nil = self.fold_op(TermOp::Eq, Ty::Bool, vec![tag, zero]);
                return Ok(self.not(nil));
            }
            let mut matched = self.false_term;
            if *open {
                // Other packages can supply additional concrete types to an open world.
                let limit = self.math_int(self.program.types.len());
                let unknown = self.fold_op(TermOp::Lt, Ty::Bool, vec![limit, tag]);
                let table = self.intern(
                    TermOp::Var(format!("$implements_{}", ty.0)),
                    Ty::Array {
                        index: Box::new(Ty::MathInt),
                        elem: Box::new(Ty::Bool),
                    },
                    vec![],
                );
                let yes = self.array_op(TermOp::Select, &[table, tag])?;
                matched = self.and(unknown, yes);
            }
            for t in implementors {
                let yes = self.tag_matches(tag, *t)?;
                matched = self.or(matched, yes)
            }
            return Ok(matched);
        }
        let literal = self.math_int(ty.0 + 1);
        Ok(self.fold_op(TermOp::Eq, Ty::Bool, vec![tag, literal]))
    }

    /// Payloads are box IDs or selections between them. Following the selection
    /// structure reuses its conditions and leaves unrelated deferred boxes untouched.
    fn unbox(&mut self, payload: TermId, ty: TypeId) -> Result<Val, VcError> {
        let node = &self.terms[payload.0 as usize];
        match (&node.op, node.args.as_slice()) {
            (TermOp::Int(id), []) => {
                if let Some(i) = usize::try_from(id).ok().and_then(|id| id.checked_sub(1))
                    && i < self.boxes.len()
                    && let Some(value) = self.box_value(i, ty)?
                {
                    return Ok(value);
                }
                self.zero_val(ty)
            }
            (TermOp::Ite, &[cond, yes, no]) => {
                let yes = self.unbox(yes, ty)?;
                let no = self.unbox(no, ty)?;
                self.mux(cond, &yes, &no)
            }
            _ => Err(VcError::InvalidIr("invalid interface payload term".into())),
        }
    }
    fn box_value(&mut self, i: usize, ty: TypeId) -> Result<Option<Val>, VcError> {
        let value = if let Some(value) = self.boxes[i].get(&ty) {
            value.clone()
        } else if let Some(deferred) = self.deferred.get(&i) {
            let context = deferred.creation.clone();
            let witness = deferred.witness.clone();
            let value = self.creating(&context).choose(ty, Choice::Payload)?;
            if let Some((name, active)) = witness {
                self.record_value(&format!("{name} (payload)"), "", active, ty, &value)?;
            }
            self.boxes[i].insert(ty, value.clone());
            value
        } else {
            return Ok(None);
        };
        Ok(Some(value))
    }

    fn choice(&mut self, ty: Ty) -> TermId {
        let sym = format!("$choose_{}", self.choose_count);
        self.choose_count += 1;
        self.intern(TermOp::Var(sym), ty, vec![])
    }

    fn creating<'e>(&'e mut self, context: &'e CreationContext<'a>) -> ValueGenerator<'e, 'a> {
        ValueGenerator {
            exec: self,
            context,
        }
    }

    fn domain_value(
        &mut self,
        id: TypeId,
        origin: Origin,
        var_tid: TermId,
    ) -> Result<Val, VcError> {
        let val = if let Type::Array { len, elem } = underlying(self.program, id)? {
            let elem_ty = convert_type(self.program, *elem)?;
            for i in 0..*len {
                let index = self.math_int(i);
                let value = self.intern(TermOp::Select, elem_ty.clone(), vec![var_tid, index]);
                self.assume_domain(value, origin.clone())?;
            }
            Val::Array(var_tid)
        } else {
            self.assume_domain(var_tid, origin)?;
            Val::Scalar(var_tid)
        };
        Ok(val)
    }
    fn assume_domain(&mut self, value: TermId, origin: Origin) -> Result<(), VcError> {
        if let Ty::Int { bits, signed } = *self.term_ty(value) {
            let (modulus, half) = int_range(bits)
                .ok_or_else(|| VcError::InvalidIr("zero-width integer type".into()))?;
            let (min, max) = if signed {
                (-&half, half - 1u8)
            } else {
                (BigInt::ZERO, modulus - 1u8)
            };
            let int_ty = Ty::Int { bits, signed };
            let min_tid = self.intern(TermOp::Int(min), int_ty.clone(), vec![]);
            let max_tid = self.intern(TermOp::Int(max), int_ty, vec![]);
            let lo = self.intern(TermOp::Le, Ty::Bool, vec![min_tid, value]);
            let hi = self.intern(TermOp::Le, Ty::Bool, vec![value, max_tid]);
            let domain = self.intern(TermOp::And, Ty::Bool, vec![lo, hi]);
            self.assumptions.push(Assumption {
                term: domain,
                origin,
            });
        }
        Ok(())
    }

    fn operand_type(&self, frame: &Frame, op: &Operand) -> Result<TypeId, VcError> {
        Ok(match op {
            Operand::Value { id } => *at(
                &self.program.funcs[frame.func.0 as usize].values,
                id.0,
                "ValueId",
            )?,
            Operand::Const { ty, .. } => *ty,
        })
    }

    fn pointer(&mut self, frame: &Frame, ptr: &Operand) -> Result<(TermId, TypeId), VcError> {
        let ty = self.operand_type(frame, ptr)?;
        let Type::Pointer { elem } = at(&self.program.types, ty.0, "TypeId")? else {
            return Err(VcError::InvalidIr("deref requires pointer".into()));
        };
        let Val::Ptr(id) = self.eval_operand(frame, ptr)? else {
            return Err(VcError::InvalidIr("deref requires pointer value".into()));
        };
        Ok((id, *elem))
    }

    fn object_candidates(
        &mut self,
        id: TermId,
        ty: TypeId,
    ) -> Result<Vec<(usize, TermId)>, VcError> {
        if let TermOp::Int(n) = &self.terms[id.0 as usize].op {
            if *n == BigInt::ZERO {
                return Ok(Vec::new());
            }
            let i = usize::try_from(n)
                .ok()
                .and_then(|n| n.checked_sub(1))
                .filter(|&i| self.storage.objects.get(i).is_some_and(|o| o.ty == ty))
                .ok_or_else(|| VcError::InvalidIr("invalid object ID".into()))?;
            return Ok(vec![(i, self.true_term)]);
        }
        let mut candidates = Vec::new();
        for i in 0..self.storage.objects.len() {
            if self.storage.objects[i].ty == ty {
                let obj = self.math_int(i + 1);
                let selected = self.intern(TermOp::Eq, Ty::Bool, vec![id, obj]);
                candidates.push((i, selected));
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
                self.true_term,
            )]),
            Place::Deref { ptr } => {
                let (id, ty) = self.pointer(frame, ptr)?;
                self.object_candidates(id, ty)
            }
            Place::FieldOf { base, field } => {
                let mut objects = self.place_objects(frame, base)?;
                for (parent, _) in &mut objects {
                    let key = ObjectData::Field {
                        parent: *parent,
                        index: *field as usize,
                    };
                    // Repeated addresses of the same embedded field share an object ID.
                    let pair = (*parent, *field as usize);
                    *parent = if let Some(&id) = self.storage.field_objects.get(&pair) {
                        debug_assert!(self.storage.objects[id].data == key);
                        id
                    } else {
                        let Type::Struct { fields } =
                            underlying(self.program, self.storage.objects[*parent].ty)?
                        else {
                            return Err(VcError::InvalidIr("expected struct address".into()));
                        };
                        self.storage.objects.push(Object {
                            ty: at(fields, *field, "field")?.ty,
                            data: key,
                        });
                        let id = self.storage.objects.len() - 1;
                        self.storage.field_objects.insert(pair, id);
                        id
                    };
                }
                Ok(objects)
            }
            _ => Err(VcError::Unsupported("address of place".into())),
        }
    }

    fn object_value(&self, i: usize) -> Result<&Val, VcError> {
        match &self.storage.objects[i].data {
            ObjectData::Owned(v) => Ok(v),
            ObjectData::Field { parent, index } => match self.object_value(*parent)? {
                Val::Struct(fs) => Ok(&fs[*index]),
                _ => Err(VcError::InvalidIr("expected struct object".into())),
            },
        }
    }
    fn object_value_mut(&mut self, i: usize) -> Result<&mut Val, VcError> {
        if let ObjectData::Field { parent, index } = self.storage.objects[i].data {
            return match self.object_value_mut(parent)? {
                Val::Struct(fs) => Ok(&mut fs[index]),
                _ => Err(VcError::InvalidIr("expected struct object".into())),
            };
        }
        let ObjectData::Owned(v) = &mut self.storage.objects[i].data else {
            unreachable!()
        };
        Ok(v)
    }

    fn deref(&mut self, id: TermId, ty: TypeId) -> Result<Val, VcError> {
        let mut value = self.zero_val(ty)?;
        for (i, selected) in self.object_candidates(id, ty)? {
            let object = self.object_value(i)?.clone();
            value = self.mux(selected, &object, &value)?;
        }
        Ok(value)
    }

    fn read_place(&mut self, frame: &Frame, place: &Place) -> Result<Val, VcError> {
        match place {
            Place::Local { local } => {
                if let Some(&i) = frame.addresses.get(local) {
                    Ok(self.object_value(i)?.clone())
                } else {
                    Ok(at(&frame.locals, local.0, "LocalId")?.clone())
                }
            }
            Place::Deref { ptr } => {
                let (id, ty) = self.pointer(frame, ptr)?;
                self.deref(id, ty)
            }
            Place::FieldOf { base, field } => {
                let Val::Struct(fields) = self.read_place(frame, base)? else {
                    return Err(VcError::InvalidIr("expected struct".into()));
                };
                Ok(at(&fields, *field, "field")?.clone())
            }
            Place::Index { base, index } => {
                let Val::Array(arr) = self.read_place(frame, base)? else {
                    return Err(VcError::InvalidIr("index requires array".into()));
                };
                let idx = self.eval_scalar(frame, index)?;
                Ok(Val::Scalar(self.array_op(TermOp::Select, &[arr, idx])?))
            }
            other => Err(VcError::Unsupported(format!("load source {other:?}"))),
        }
    }

    fn write_place(&mut self, frame: &mut Frame, place: &Place, val: Val) -> Result<(), VcError> {
        match place {
            Place::Local { local } => {
                if let Some(&i) = frame.addresses.get(local) {
                    *self.object_value_mut(i)? = val;
                } else {
                    *at_mut(&mut frame.locals, local.0, "LocalId")? = val;
                }
            }
            Place::Deref { ptr } => {
                let (id, ty) = self.pointer(frame, ptr)?;
                for (i, selected) in self.object_candidates(id, ty)? {
                    let old = self.object_value(i)?.clone();
                    let updated = self.mux(selected, &val, &old)?;
                    *self.object_value_mut(i)? = updated;
                }
            }
            Place::FieldOf { base, field } => {
                let Val::Struct(mut fields) = self.read_place(frame, base)? else {
                    return Err(VcError::InvalidIr("expected struct".into()));
                };
                *at_mut(&mut fields, *field, "field")? = val;
                self.write_place(frame, base, Val::Struct(fields))?;
            }
            Place::Index { base, index } => {
                let Val::Array(arr) = self.read_place(frame, base)? else {
                    return Err(VcError::InvalidIr("index requires array".into()));
                };
                let Val::Scalar(value) = val else {
                    return Err(VcError::Unsupported("non-scalar array element".into()));
                };
                let idx = self.eval_scalar(frame, index)?;
                let updated = self.array_op(TermOp::Store, &[arr, idx, value])?;
                self.write_place(frame, base, Val::Array(updated))?;
            }
            other => return Err(VcError::Unsupported(format!("assignment target {other:?}"))),
        }
        Ok(())
    }

    fn trap(
        &mut self,
        frame: &mut Frame,
        origin: &ir::Origin,
        active: TermId,
        trap: ir::TrapKind,
        condition: TermId,
    ) {
        let panic = self.and(active, condition);
        frame.panicked = self.or(frame.panicked, panic);
        if trap == ir::TrapKind::Panic {
            self.explicit_panic = self.or(self.explicit_panic, panic);
            if self.spec.allow_panic {
                return;
            }
        }
        let safe = self.not(condition);
        self.obligations.push(Obligation {
            kind: ObligationKind::Trap(trap),
            guard: active,
            predicate: safe,
            origin: to_origin(frame, origin),
        });
    }

    fn bits(
        &mut self,
        name: &str,
        args: &[TermId],
        frame: &mut Frame,
        origin: &ir::Origin,
        active: TermId,
    ) -> Result<Vec<TermId>, VcError> {
        let width = if name == "bits.Div32" { 32 } else { 64 };
        let word = Ty::Int {
            bits: width,
            signed: false,
        };
        let (modulus, _) = int_range(width).expect("intrinsic width is nonzero");
        let modulus = self.math_int(modulus);
        let zero = self.intern(TermOp::Int(0.into()), word.clone(), vec![]);
        let one = self.intern(TermOp::Int(1.into()), word.clone(), vec![]);
        match (name, args) {
            ("bits.Add64" | "bits.Sub64", [x, y, c]) => {
                let invalid = self.intern(TermOp::Lt, Ty::Bool, vec![one, *c]);
                self.trap(frame, origin, active, ir::TrapKind::BitsCarry, invalid);
                let add = name == "bits.Add64";
                let op = if add { TermOp::Add } else { TermOp::Sub };
                let xy = self.intern(op.clone(), Ty::MathInt, vec![*x, *y]);
                let raw = self.intern(op, Ty::MathInt, vec![xy, *c]);
                let (flag, fixed) = if add {
                    (
                        self.intern(TermOp::Le, Ty::Bool, vec![modulus, raw]),
                        self.intern(TermOp::Sub, Ty::MathInt, vec![raw, modulus]),
                    )
                } else {
                    (
                        self.intern(TermOp::Lt, Ty::Bool, vec![raw, zero]),
                        self.intern(TermOp::Add, Ty::MathInt, vec![raw, modulus]),
                    )
                };
                // raw is off by at most one modulus, so the carry picks the
                // wrapped sum without a nonlinear mod.
                Ok(vec![
                    self.intern(TermOp::Ite, word, vec![flag, fixed, raw]),
                    self.ite(flag, one, zero),
                ])
            }
            ("bits.Mul64", [x, y]) => {
                let prod = self.intern(TermOp::Mul, Ty::MathInt, vec![*x, *y]);
                Ok(vec![
                    self.intern(TermOp::Quo, word.clone(), vec![prod, modulus]),
                    self.intern(TermOp::Convert, word, vec![prod]),
                ])
            }
            ("bits.Div64" | "bits.Div32", [hi, lo, d]) => {
                let div_zero = self.intern(TermOp::Eq, Ty::Bool, vec![*d, zero]);
                let high_ge_divisor = self.intern(TermOp::Le, Ty::Bool, vec![*d, *hi]);
                let nonzero = self.not(div_zero);
                let overflow = self.and(nonzero, high_ge_divisor);
                self.trap(frame, origin, active, ir::TrapKind::DivZero, div_zero);
                self.trap(frame, origin, active, ir::TrapKind::Div64Overflow, overflow);
                let high = self.intern(TermOp::Mul, Ty::MathInt, vec![*hi, modulus]);
                let num = self.intern(TermOp::Add, Ty::MathInt, vec![high, *lo]);
                Ok(vec![
                    self.intern(TermOp::Quo, word.clone(), vec![num, *d]),
                    self.intern(TermOp::Rem, word, vec![num, *d]),
                ])
            }
            ("bits.Len64" | "bits.LeadingZeros64", [x]) => {
                let int = Ty::Int {
                    bits: 64,
                    signed: true,
                };
                let width = self.intern(TermOp::Int(64.into()), int.clone(), vec![]);
                let mut len = width;
                // TODO: Use a dedicated TermOp or bit-vector encoding.
                for k in (0..64).rev() {
                    let threshold = self.math_int(BigInt::from(1) << k);
                    let below = self.intern(TermOp::Lt, Ty::Bool, vec![*x, threshold]);
                    let value = self.intern(TermOp::Int(k.into()), int.clone(), vec![]);
                    len = self.ite(below, value, len);
                }
                if name == "bits.LeadingZeros64" {
                    len = self.intern(TermOp::Sub, int, vec![width, len]);
                }
                Ok(vec![len])
            }
            _ => Err(VcError::InvalidIr(format!(
                "unknown intrinsic or arity {name}"
            ))),
        }
    }

    // Fold concrete expressions and contradictory guards before following a branch or loop.
    fn fold_op(&mut self, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
        let value = match args.as_slice() {
            [x] if op == TermOp::Convert
                && let TermOp::Int(n) = &self.terms[x.0 as usize].op =>
            {
                n.clone()
            }
            [x, y] => {
                let (a, b) = (&self.terms[x.0 as usize], &self.terms[y.0 as usize]);
                if op == TermOp::And
                    && (a.op == TermOp::Not && a.args == [*y]
                        || b.op == TermOp::Not && b.args == [*x])
                {
                    return self.false_term;
                }
                let (TermOp::Int(a), TermOp::Int(b)) = (&a.op, &b.op) else {
                    return self.intern(op, ty, args);
                };
                match op {
                    TermOp::Eq => return self.bool_term(a == b),
                    TermOp::Lt => return self.bool_term(a < b),
                    TermOp::Le => return self.bool_term(a <= b),
                    TermOp::Add => a + b,
                    TermOp::Sub => a - b,
                    TermOp::Mul => a * b,
                    TermOp::BitAnd => a & b,
                    TermOp::Rem if *b != BigInt::ZERO => a % b,
                    _ => return self.intern(op, ty, args),
                }
            }
            _ => return self.intern(op, ty, args),
        };
        if matches!(ty, Ty::Int { bits: 1.., .. } | Ty::MathInt) {
            self.int_literal(value, ty)
        } else {
            self.intern(op, ty, args)
        }
    }

    fn int_literal(&mut self, mut value: BigInt, ty: Ty) -> TermId {
        if let Ty::Int { bits, signed } = ty
            && let Some((modulus, half)) = int_range(bits)
        {
            value %= &modulus;
            if value < BigInt::ZERO {
                value += &modulus;
            }
            if signed && value >= half {
                value -= modulus;
            }
        }
        self.intern(TermOp::Int(value), ty, vec![])
    }

    fn eval_op(&mut self, op: Op, res_ty: Ty, mut args: Vec<TermId>) -> Result<TermId, VcError> {
        // Ne, Gt and Ge canonicalize to Not(Eq), and Lt or Le with swapped operands.
        let (top, ty) = match op {
            Op::Add => (TermOp::Add, res_ty),
            Op::Sub => (TermOp::Sub, res_ty),
            Op::Mul => (TermOp::Mul, res_ty),
            Op::Quo => (TermOp::Quo, res_ty),
            Op::Rem => (TermOp::Rem, res_ty),
            Op::Convert => {
                if let [arg] = args.as_slice()
                    && matches!(res_ty, Ty::Str | Ty::Sort(_))
                    && self.term_ty(*arg) == &res_ty
                {
                    return Ok(*arg);
                }
                // Widening keeps every value in range, so no wrap is needed.
                if let (
                    [arg],
                    Ty::Int {
                        bits: to,
                        signed: to_signed,
                    },
                ) = (args.as_slice(), &res_ty)
                    && !matches!(self.terms[arg.0 as usize].op, TermOp::Int(_))
                    && let Ty::Int {
                        bits: from,
                        signed: from_signed,
                    } = *self.term_ty(*arg)
                    && (from_signed == *to_signed && from <= *to
                        || !from_signed && *to_signed && from < *to)
                {
                    return Ok(*arg);
                }
                (TermOp::Convert, res_ty)
            }
            Op::And => (TermOp::BitAnd, res_ty),
            Op::Or => (TermOp::BitOr, res_ty),
            Op::Xor => (TermOp::BitXor, res_ty),
            Op::AndNot => (TermOp::BitAndNot, res_ty),
            Op::Shr => (TermOp::Shr, res_ty),
            Op::Shl => (TermOp::Shl, res_ty),
            Op::Com => (TermOp::BitNot, res_ty),
            Op::Neg => (TermOp::Neg, res_ty),
            Op::Eq => (TermOp::Eq, Ty::Bool),
            Op::Ne => {
                let eq = self.fold_op(TermOp::Eq, Ty::Bool, args);
                return Ok(self.not(eq));
            }
            Op::Lt => (TermOp::Lt, Ty::Bool),
            Op::Le => (TermOp::Le, Ty::Bool),
            Op::Gt | Op::Ge => {
                if args.len() != 2 {
                    return Err(VcError::InvalidIr(format!("{op:?} expects 2 operands")));
                }
                args.swap(0, 1);
                (if op == Op::Gt { TermOp::Lt } else { TermOp::Le }, Ty::Bool)
            }
            Op::Not => (TermOp::Not, Ty::Bool),
            other => return Err(VcError::Unsupported(format!("eval op {other:?}"))),
        };
        Ok(self.fold_op(top, ty, args))
    }

    fn eval_operand(&mut self, frame: &Frame, op: &Operand) -> Result<Val, VcError> {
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
                    underlying(self.program, *ty)?,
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
            } => match convert_type(self.program, *ty)? {
                int_ty @ Ty::Int { .. } => {
                    let n = match int {
                        Some(s) => s.parse::<BigInt>().map_err(|e| {
                            VcError::InvalidIr(format!("invalid int constant {s:?}: {e}"))
                        })?,
                        None => BigInt::ZERO,
                    };
                    Ok(Val::Scalar(self.int_literal(n, int_ty)))
                }
                ty @ Ty::Str => {
                    if !string_hex.len().is_multiple_of(2)
                        || !string_hex
                            .bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                    {
                        return Err(VcError::InvalidIr(
                            "string literal requires lowercase hex bytes".into(),
                        ));
                    }
                    Ok(Val::Scalar(self.intern(
                        TermOp::StringLiteral(string_hex.clone()),
                        ty,
                        vec![],
                    )))
                }
                Ty::Bool => Ok(Val::Scalar(self.bool_term(*b))),
                other => Err(VcError::Unsupported(format!("constant of type {other:?}"))),
            },
        }
    }

    fn empty_slice_array(&mut self, elem: TypeId) -> Result<TermId, VcError> {
        let Val::Scalar(zero) = self.zero_val(elem)? else {
            return Err(VcError::Unsupported("non-scalar slice element".into()));
        };
        Ok(self.intern(
            TermOp::ConstArray,
            Ty::Array {
                index: Box::new(Ty::MathInt),
                elem: Box::new(self.term_ty(zero).clone()),
            },
            vec![zero],
        ))
    }

    fn set_value(&mut self, frame: &mut Frame, dst: ir::ValueId, val: Val) -> Result<(), VcError> {
        if frame.func == self.harness
            && let Val::Slice(slice) = &val
        {
            let Type::Slice { elem } = underlying(
                self.program,
                *at(
                    &self.program.funcs[frame.func.0 as usize].values,
                    dst.0,
                    "ValueId",
                )?,
            )?
            else {
                return Err(VcError::InvalidIr("slice has non-slice SSA type".into()));
            };
            let mut backing = self.empty_slice_array(*elem)?;
            for &(index, selected) in &slice.backing {
                let array = self.backing_array(index)?;
                backing = self.ite(selected, array, backing);
            }
            frame.slice_backings.insert(dst, backing);
        }
        let slot = at_mut(&mut frame.values, dst.0, "ValueId")?;
        if slot.is_some() {
            return Err(VcError::InvalidIr(format!(
                "ValueId {} defined more than once",
                dst.0
            )));
        }
        *slot = Some(val);
        frame.defined_values.push(dst);
        Ok(())
    }

    fn binding(&mut self, frame: &Frame, op: &Operand, name: &str) -> Result<TermId, VcError> {
        let ty = self.operand_type(frame, op)?;
        if frame.func == self.harness
            && let Type::Slice { elem } = underlying(self.program, ty)?
        {
            let Val::Slice(slice) = self.eval_operand(frame, op)? else {
                return Err(VcError::InvalidIr("expected slice binding".into()));
            };
            let empty = self.empty_slice_array(*elem)?;
            let backing = match op {
                Operand::Value { id } => *frame
                    .slice_backings
                    .get(id)
                    .ok_or_else(|| VcError::InvalidIr("missing slice snapshot".into()))?,
                Operand::Const { .. } => empty,
            };
            let view = TermOp::SliceView(slice.window);
            return Ok(self.intern(view, self.term_ty(empty).clone(), vec![backing, empty]));
        }
        if let Type::Interface {
            open, implementors, ..
        } = underlying(self.program, ty)?
        {
            let Val::Iface { tag, .. } = self.eval_operand(frame, op)? else {
                return Err(VcError::InvalidIr("expected interface binding".into()));
            };
            if *open {
                return Ok(tag);
            }
            let mut result = self.math_int(0);
            for (i, t) in implementors.iter().enumerate() {
                let matched = self.tag_matches(tag, *t)?;
                let ordinal = self.math_int(i + 1);
                result = self.ite(matched, ordinal, result)
            }
            return Ok(result);
        }
        if !matches!(underlying(self.program, ty)?, Type::Struct { .. }) {
            return self.eval_scalar(frame, op);
        }
        // Represent a struct snapshot by its leaves in declaration and array-index order.
        let v = self.eval_operand(frame, op)?;
        let mut leaves = Vec::new();
        self.struct_leaves(ty, &v, &mut leaves, None)
            .map_err(|err| match err {
                VcError::Unsupported(reason) => {
                    VcError::Unsupported(format!("spec {} binding {name}: {reason}", self.spec.id))
                }
                other => other,
            })?;
        let zero = self.math_int(0);
        let mut arr = self.intern(
            TermOp::ConstArray,
            Ty::Array {
                index: Box::new(Ty::MathInt),
                elem: Box::new(Ty::MathInt),
            },
            vec![zero],
        );
        for (i, leaf) in leaves.into_iter().enumerate() {
            let index = self.math_int(i);
            arr = self.array_op(TermOp::Store, &[arr, index, leaf])?;
        }
        Ok(arr)
    }

    fn struct_leaves(
        &mut self,
        ty: TypeId,
        v: &Val,
        out: &mut Vec<TermId>,
        mut pointees: Option<&mut Vec<TypeId>>,
    ) -> Result<(), VcError> {
        match (underlying(self.program, ty)?, v) {
            (Type::Struct { fields }, Val::Struct(values)) => {
                for (f, v) in fields.iter().zip(values) {
                    self.struct_leaves(f.ty, v, out, pointees.as_deref_mut())?
                }
            }
            (Type::Array { len, elem }, Val::Array(arr)) => {
                for i in 0..*len {
                    let index = self.math_int(i);
                    let item = self.array_op(TermOp::Select, &[*arr, index])?;
                    self.struct_leaves(*elem, &Val::Scalar(item), out, pointees.as_deref_mut())?
                }
            }
            (Type::Bool, Val::Scalar(b)) => {
                let yes = self.math_int(1);
                let no = self.math_int(0);
                out.push(self.ite(*b, yes, no))
            }
            (Type::External { name }, _) if name == "func" => {
                return Err(VcError::Unsupported(
                    "whole struct snapshot with function field: observe the field directly".into(),
                ));
            }
            (Type::String, _) if pointees.is_none() => {
                return Err(VcError::Unsupported(
                    "whole struct snapshot with string field: observe the field directly".into(),
                ));
            }
            (Type::Pointer { elem }, Val::Ptr(ptr)) => {
                out.push(*ptr);
                if let Some(path) = pointees {
                    self.function_inputs(ty, *ptr, *elem, out, path)?;
                }
            }
            (_, Val::Ptr(t) | Val::Scalar(t)) => out.push(*t),
            _ => return Err(VcError::Unsupported("struct snapshot field".into())),
        }
        Ok(())
    }

    fn eval_scalar(&mut self, frame: &Frame, op: &Operand) -> Result<TermId, VcError> {
        match self.eval_operand(frame, op)? {
            Val::Scalar(id) | Val::Ptr(id) | Val::Array(id) | Val::Iface { tag: id, .. } => Ok(id),
            other => Err(VcError::Unsupported(format!(
                "non-scalar operand {other:?}"
            ))),
        }
    }
}

fn falls_through(
    block: &[Stmt],
    mut live: bool,
    jumps: &mut std::collections::HashSet<ir::LabelId>,
) -> bool {
    for stmt in block {
        match stmt {
            Stmt::Label { target, .. } => live |= jumps.remove(target),
            Stmt::Jump { target, .. } if live => {
                jumps.insert(*target);
                live = false;
            }
            Stmt::Return { .. }
            | Stmt::Trap {
                trap: ir::TrapKind::Panic,
                cond: Operand::Const { bool: true, .. },
                ..
            } => live = false,
            Stmt::If { then, els, .. } if live => {
                let y = falls_through(then, true, jumps);
                let n = falls_through(els, true, jumps);
                live = y || n;
            }
            _ => (),
        }
    }
    live
}

fn at<'v, T>(v: &'v [T], id: u32, what: &str) -> Result<&'v T, VcError> {
    v.get(id as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("{what} {id} out of range")))
}

fn at_mut<'v, T>(v: &'v mut [T], id: u32, what: &str) -> Result<&'v mut T, VcError> {
    v.get_mut(id as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("{what} {id} out of range")))
}

pub(crate) fn underlying(program: &Program, id: TypeId) -> Result<&Type, VcError> {
    match at(&program.types, id.0, "TypeId")? {
        Type::Named { underlying, .. } => at(&program.types, underlying.0, "TypeId"),
        ty => Ok(ty),
    }
}

fn convert_type(program: &Program, id: TypeId) -> Result<Ty, VcError> {
    match underlying(program, id)? {
        Type::Array { elem, .. } => {
            let element = underlying(program, *elem)?;
            if matches!(element, Type::Array { .. } | Type::External { .. }) {
                return Err(VcError::Unsupported(format!("array element {element:?}")));
            }
            Ok(Ty::Array {
                index: Box::new(Ty::MathInt),
                elem: Box::new(convert_type(program, *elem)?),
            })
        }
        source => scalar_type(source, id),
    }
}

fn scalar_type(source: &Type, id: TypeId) -> Result<Ty, VcError> {
    match source {
        Type::Int { bits, signed } => Ok(Ty::Int {
            bits: *bits,
            signed: *signed,
        }),
        Type::External { name } if name == "func" => Ok(Ty::Sort(format!("Func_{}", id.0))),
        Type::String => Ok(Ty::Str),
        Type::Bool => Ok(Ty::Bool),
        other => Err(VcError::Unsupported(format!("type {other:?}"))),
    }
}

fn to_origin(frame: &Frame, o: &ir::Origin) -> Origin {
    Origin {
        func: frame.func,
        stmt: o.stmt,
        span: frame.dispatch_span.or(o.span),
        spec: o.spec.clone(),
    }
}

fn stmt_name(stmt: &Stmt) -> &'static str {
    match stmt {
        Stmt::Assign { .. } => "assign",
        Stmt::Eval { .. } => "eval",
        Stmt::Call { .. } => "call",
        Stmt::Load { .. } => "load",
        Stmt::AddrOf { .. } => "addr_of",
        Stmt::New { .. } => "new",
        Stmt::If { .. } => "if",
        Stmt::Loop { .. } => "loop",
        Stmt::Trap { .. } => "trap",
        Stmt::Assume { .. } => "assume",
        Stmt::Assert { .. } => "assert",
        Stmt::Choose { .. } => "choose",
        Stmt::Raw { .. } => "raw",
        Stmt::Label { .. } => "label",
        Stmt::Jump { .. } => "jump",
        Stmt::Break { .. } => "break",
        Stmt::Continue { .. } => "continue",
        Stmt::Return { .. } => "return",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assigning_a_slice_on_a_symbolic_branch_reports_the_merge_limit() {
        let mut wire: serde_json::Value = serde_json::from_str(include_str!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap();
        let types = wire["types"].as_array_mut().unwrap();
        let array = types.len();
        let pointer = array + 1;
        let slice = array + 2;
        types.extend([
            serde_json::json!({"kind":"array","len":1,"elem":0}),
            serde_json::json!({"kind":"pointer","elem":array}),
            serde_json::json!({"kind":"slice","elem":0}),
        ]);
        let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
        wire["funcs"][harness]["locals"] = serde_json::json!([{"name":"s","type":slice}]);
        wire["funcs"][harness]["values"] = serde_json::json!([pointer, slice, 1]);
        wire["funcs"][harness]["body"] = serde_json::json!([
            {"kind":"new","stmt":0,"dst":0,"type":array},
            {"kind":"eval","stmt":1,"dst":1,"op":"slice","type":slice,"args":[
                {"kind":"value","id":0},{"kind":"const","type":0,"int":"0"},{"kind":"const","type":0,"int":"1"}]},
            {"kind":"choose","stmt":2,"dst":2},
            {"kind":"if","stmt":3,"cond":{"kind":"value","id":2},"else":[],
             "then":[{"kind":"assign","stmt":4,"dst":{"kind":"local","local":0},"src":{"kind":"value","id":1}}]}
        ]);
        let p: Program = serde_json::from_value(wire).unwrap();
        let err = generate(&p, &p.specs[0]).unwrap_err();
        assert_eq!(
            err,
            VcError::Unsupported("cannot merge distinct slices on a symbolic branch".into())
        );
    }

    #[test]
    fn allocate_checks_loop_addresses() {
        let mut wire: serde_json::Value = serde_json::from_str(include_str!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap();
        for block in ["head", "body", "post"] {
            let mut stmt = serde_json::json!({
                "kind": "loop", "stmt": 0, "head": [], "body": [], "post": [],
                "cond": {"kind": "const", "type": 1, "bool": true}
            });
            stmt[block] = serde_json::json!([{
                "kind": "addr_of", "stmt": 1, "dst": 0, "src": {"kind": "local", "local": 999}
            }]);
            wire["funcs"][1]["body"] = serde_json::json!([stmt]);
            let p: Program = serde_json::from_value(wire.clone()).unwrap();
            let err = generate(&p, &p.specs[0]).unwrap_err();
            assert!(
                matches!(&err, VcError::InvalidIr(s) if s.contains("local")),
                "{block}: {err}"
            );
        }
    }

    #[test]
    fn returns_keeps_the_same_post_result_across_call_boundaries() {
        let mut wire: serde_json::Value = serde_json::from_str(include_str!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap();
        // Both callees return a fresh boolean after the same symbolic panic.
        wire["funcs"][1]["results"][0] = 1.into();
        wire["funcs"][1]["values"][0] = 1.into();
        wire["funcs"][2]["values"][3] = 1.into();
        wire["funcs"][2]["body"][6]["text"] = "post_r".into();
        wire["funcs"][1]["body"] = serde_json::json!([
            {"kind":"choose","stmt":0,"dst":0},
            {"kind":"return","stmt":1,"vals":[{"kind":"value","id":0}]}
        ]);
        wire["funcs"][2]["body"][3] = serde_json::json!({
            "kind":"trap","stmt":3,"trap":"no_panic","cond":{"kind":"value","id":1}
        });
        let mut p: Program = serde_json::from_value(wire).unwrap();
        let post_result = |p: &Program| {
            let vc = generate(p, &p.specs[0]).unwrap();
            let post = vc.obligations.last().unwrap().predicate;
            let result = vc.terms[post.0 as usize].args[1]; // post_r
            vc.terms[result.0 as usize].clone()
        };
        let inline = post_result(&p);
        assert!(matches!(inline.op, TermOp::Var(_)));
        p.specs[0].opaque.push("Quotient".into());
        assert_eq!(post_result(&p), inline);
    }

    #[test]
    fn inline_depth_counts_source_calls() {
        let mut wire: serde_json::Value = serde_json::from_str(include_str!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap();
        let empty = wire["funcs"][0].clone();
        let mut functions = vec![empty.clone(); 16];
        for (i, f) in functions.iter_mut().enumerate().take(15).skip(1) {
            f["body"] = serde_json::json!([{"kind":"call","stmt":0,"callee":{"kind":"func","func":i+1,"iface":0,"name":""},"dsts":[],"args":[]}]);
        }
        wire["funcs"] = functions.into();
        wire["specs"][0]["harness"] = 2.into();
        let p: Program = serde_json::from_value(wire.clone()).unwrap();
        generate(&p, &p.specs[0]).unwrap();
        wire["specs"][0]["harness"] = 1.into();
        let p: Program = serde_json::from_value(wire).unwrap();
        assert!(
            matches!(generate(&p,&p.specs[0]),Err(VcError::Unsupported(s)) if s.contains("depth 12"))
        );
    }

    #[test]
    fn later_assumption_cannot_hide_an_earlier_trap() {
        let mut program: ir::Program = serde_json::from_str(include_str!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap();
        let spec = &program.specs[2];
        let body = &mut program.funcs[spec.harness.0 as usize].body;
        let Stmt::Assert { origin, .. } = body.pop().unwrap() else {
            panic!("expected final postcondition");
        };
        body.push(Stmt::Assume {
            origin,
            cond: Operand::Const {
                ty: ir::TypeId(1),
                int: None,
                string_hex: String::new(),
                bool: false,
            },
        });
        let vc = generate(&program, spec).unwrap();
        let assumption = vc.assumptions.last().unwrap().term;
        let term = &vc.terms[assumption.0 as usize];
        assert_eq!(term.op, TermOp::Implies);
        assert_eq!(term.args[0], vc.obligations[0].predicate);
    }
}
