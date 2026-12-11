//! Symbolic execution of a spec harness into verification conditions.

use num_bigint::BigInt;

use crate::ir::{self, CalleeKind, Func, FuncId, Op, Operand, Place, Program, Stmt, Type, TypeId};
use crate::state::{Frame, Object, Storage, Val};
use crate::term::{self, TermId, TermOp, TermTable, Ty, int_range};
use crate::{
    Assumption, Obligation, ObligationKind, Origin, RawId, RawSmt, VcError, VerificationConditions,
};

/// Generates verification conditions by symbolically executing the harness of `spec`.
pub fn generate(program: &Program, spec: &ir::Spec) -> Result<VerificationConditions, VcError> {
    if program.version != 1 {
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
        harness: spec.harness,
        terms,
        raws: Vec::new(),
        assumptions: Vec::new(),
        obligations: Vec::new(),
        call_stack: Vec::new(),
        choose_count: 0,
        true_term,
        false_term,
    };

    let (results, _) = exec.run_func(spec.harness, Vec::new(), true_term)?;
    if !results.is_empty() {
        return Err(VcError::InvalidIr(format!(
            "harness {} must not return values",
            spec.id
        )));
    }

    Ok(VerificationConditions {
        spec: spec.id.clone(),
        smt_defs: spec.smt_defs.iter().map(|d| d.text.clone()).collect(),
        terms: exec.terms,
        raws: exec.raws,
        assumptions: exec.assumptions,
        obligations: exec.obligations,
    })
}

struct Executor<'a> {
    program: &'a Program,
    storage: Storage,
    /// Choose, Assume, Raw and Assert statements are only valid in this function.
    harness: FuncId,
    terms: TermTable,
    raws: Vec<RawSmt>,
    assumptions: Vec<Assumption>,
    obligations: Vec<Obligation>,
    call_stack: Vec<FuncId>,
    choose_count: u32,
    true_term: TermId,
    false_term: TermId,
}

impl<'a> Executor<'a> {
    fn intern(&mut self, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
        term::intern(&mut self.terms, op, ty, args)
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
        if matches!(
            at(&self.program.types, ty_id.0, "TypeId")?,
            Type::Pointer { .. }
        ) {
            return Ok(Val::Ptr(self.intern(
                TermOp::Int(BigInt::ZERO),
                Ty::MathInt,
                vec![],
            )));
        }
        match convert_type(self.program, ty_id)? {
            ty @ Ty::Int { .. } => {
                let z = self.intern(TermOp::Int(BigInt::ZERO), ty, vec![]);
                Ok(Val::Scalar(z))
            }
            Ty::Bool => Ok(Val::Scalar(self.false_term)),
            Ty::Array { index, elem } => {
                let zero = match elem.as_ref() {
                    Ty::Bool => self.false_term,
                    Ty::Int { .. } => self.intern(TermOp::Int(BigInt::ZERO), *elem.clone(), vec![]),
                    other => return Err(VcError::Unsupported(format!("array element {other:?}"))),
                };
                Ok(Val::Array(self.intern(
                    TermOp::ConstArray,
                    Ty::Array { index, elem },
                    vec![zero],
                )))
            }
            other => Err(VcError::Unsupported(format!("zero value for {other:?}"))),
        }
    }

    fn run_func(
        &mut self,
        func_id: FuncId,
        args: Vec<Val>,
        path: TermId,
    ) -> Result<(Vec<Val>, TermId), VcError> {
        if self.call_stack.contains(&func_id) {
            return Err(VcError::Unsupported("recursive function call".into()));
        }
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

        let mut frame = Frame {
            func: func_id,
            locals,
            values: vec![None; func.values.len()],
            call_guard: path,
            path,
            returned: self.false_term,
            panicked: self.false_term,
            broke: self.false_term,
            continued: self.false_term,
            jumped: vec![None; func.labels as usize],
            results: Vec::new(),
        };

        self.call_stack.push(func_id);
        let exec_res = self.exec_block(func, &mut frame, &func.body);
        self.call_stack.pop();
        exec_res?;

        if !func.results.is_empty() && frame.returned != self.true_term {
            return Err(VcError::InvalidIr(format!(
                "function {} finished without returning",
                func.name
            )));
        }
        Ok((frame.results, frame.path))
    }

    fn exec_block(
        &mut self,
        func: &Func,
        frame: &mut Frame,
        block: &[Stmt],
    ) -> Result<(), VcError> {
        for stmt in block {
            if frame.returned == self.true_term {
                break;
            }
            self.exec_stmt(func, frame, stmt)?;
        }
        Ok(())
    }

    fn exec_stmt(&mut self, func: &Func, frame: &mut Frame, stmt: &Stmt) -> Result<(), VcError> {
        let harness_only = matches!(
            stmt,
            Stmt::Choose { .. } | Stmt::Raw { .. } | Stmt::Assume { .. } | Stmt::Assert { .. }
        );
        if harness_only && frame.func != self.harness {
            return Err(VcError::InvalidIr(format!(
                "{} statement outside harness",
                stmt_name(stmt)
            )));
        }
        match stmt {
            Stmt::Assign { dst, src, .. } => {
                let val = self.eval_operand(frame, src)?;
                self.write_place(frame, dst, val)
            }
            Stmt::New { dst, ty, .. } => {
                let value = self.zero_val(*ty)?;
                self.storage.objects.push(Object { ty: *ty, value });
                let id = self.intern(
                    TermOp::Int(self.storage.objects.len().into()),
                    Ty::MathInt,
                    vec![],
                );
                set_value(frame, *dst, Val::Ptr(id))
            }
            Stmt::Load { dst, src, .. } => {
                let val = self.read_place(frame, src)?;
                set_value(frame, *dst, val)
            }

            Stmt::Eval {
                dst, op, args, ty, ..
            } => {
                let res_ty = convert_type(self.program, *ty)?;
                let term_args = args
                    .iter()
                    .map(|arg| self.eval_scalar(frame, arg))
                    .collect::<Result<Vec<_>, _>>()?;
                let tid = self.eval_op(*op, res_ty, term_args)?;
                set_value(frame, *dst, Val::Scalar(tid))
            }

            Stmt::Call {
                dsts, callee, args, ..
            } => {
                if callee.kind != CalleeKind::Func {
                    return Err(VcError::Unsupported(format!(
                        "callee kind {:?}",
                        callee.kind
                    )));
                }
                let arg_vals = args
                    .iter()
                    .map(|arg| self.eval_operand(frame, arg))
                    .collect::<Result<Vec<_>, _>>()?;
                let (results, path) = self.run_func(callee.func, arg_vals, frame.path)?;
                frame.path = path;
                if results.len() != dsts.len() {
                    return Err(VcError::InvalidIr(format!(
                        "call returned {} values into {} destinations",
                        results.len(),
                        dsts.len()
                    )));
                }
                for (&dst, val) in dsts.iter().zip(results) {
                    set_value(frame, dst, val)?;
                }
                Ok(())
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
                if matches!(source_ty, Type::Pointer { .. }) {
                    return Err(VcError::Unsupported("symbolic pointer".into()));
                }
                let dst_ty = convert_type(self.program, id)?;
                // TODO: let the encoder name free symbols from TermOp::Var ids so vcgen and
                // smtenc stop sharing a string namespace by convention.
                // Leading '$' avoids collisions with Go identifiers and pre_*/post_* raw bindings.
                let sym = format!("$choose_{}", self.choose_count);
                self.choose_count += 1;
                let var_tid = self.intern(TermOp::Var(sym), dst_ty.clone(), vec![]);

                let origin = to_origin(frame.func, origin);
                let val = if let Type::Array { len, elem } = source_ty {
                    let elem_ty = convert_type(self.program, *elem)?;
                    for i in 0..*len {
                        let index = self.intern(TermOp::Int(i.into()), Ty::MathInt, vec![]);
                        let value =
                            self.intern(TermOp::Select, elem_ty.clone(), vec![var_tid, index]);
                        self.assume_domain(value, origin.clone())?;
                    }
                    Val::Array(var_tid)
                } else {
                    self.assume_domain(var_tid, origin)?;
                    Val::Scalar(var_tid)
                };
                set_value(frame, *dst, val)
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
                    .map(|b| self.eval_scalar(frame, &b.val))
                    .collect::<Result<Vec<_>, _>>()?;

                let raw_id = RawId(self.raws.len() as u32);
                self.raws.push(RawSmt {
                    text: text.clone(),
                    binds: binds.iter().map(|b| b.name.clone()).collect(),
                    origin: to_origin(frame.func, origin),
                });
                let tid = self.intern(TermOp::Raw(raw_id), dst_ty, bind_terms);
                set_value(frame, *dst, Val::Scalar(tid))
            }

            Stmt::Assume { origin, cond } => {
                let term = self.eval_scalar(frame, cond)?;
                if *self.term_ty(term) != Ty::Bool {
                    return Err(VcError::InvalidIr("Assume condition is not Bool".into()));
                }
                let term = self.under_path(TermOp::Implies, frame.path, term);
                self.assumptions.push(Assumption {
                    term,
                    origin: to_origin(frame.func, origin),
                });
                Ok(())
            }

            // TODO: once If and conditional Return land, model traps as panicked |= path and cond
            // and derive guards from path, returned and panicked instead of narrowing path here.
            Stmt::Trap { origin, trap, cond } => {
                let cond_tid = self.eval_scalar(frame, cond)?;
                if *self.term_ty(cond_tid) != Ty::Bool {
                    return Err(VcError::InvalidIr("Trap condition is not Bool".into()));
                }
                let safe = self.intern(TermOp::Not, Ty::Bool, vec![cond_tid]);
                self.obligations.push(Obligation {
                    kind: ObligationKind::Trap(*trap),
                    guard: frame.path,
                    predicate: safe,
                    origin: to_origin(frame.func, origin),
                });
                frame.path = self.under_path(TermOp::And, frame.path, safe);
                Ok(())
            }

            Stmt::Assert { origin, cond } => {
                let pred = self.eval_scalar(frame, cond)?;
                if *self.term_ty(pred) != Ty::Bool {
                    return Err(VcError::InvalidIr("Assert condition is not Bool".into()));
                }
                self.obligations.push(Obligation {
                    kind: ObligationKind::Postcondition,
                    guard: frame.path,
                    predicate: pred,
                    origin: to_origin(frame.func, origin),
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
                frame.results = vals
                    .iter()
                    .map(|v| self.eval_operand(frame, v))
                    .collect::<Result<_, _>>()?;
                frame.returned = self.true_term;
                Ok(())
            }

            other => Err(VcError::Unsupported(format!(
                "statement {}",
                stmt_name(other)
            ))),
        }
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

    fn object_index(&mut self, frame: &Frame, ptr: &Operand) -> Result<usize, VcError> {
        let Val::Ptr(t) = self.eval_operand(frame, ptr)? else {
            return Err(VcError::Unsupported("non-concrete pointer".into()));
        };
        let TermOp::Int(n) = &self.terms[t.0 as usize].op else {
            return Err(VcError::Unsupported("symbolic pointer".into()));
        };
        usize::try_from(n)
            .ok()
            .and_then(|n| n.checked_sub(1))
            .filter(|&i| i < self.storage.objects.len())
            .ok_or_else(|| VcError::InvalidIr("invalid object ID".into()))
    }

    fn read_place(&mut self, frame: &Frame, place: &Place) -> Result<Val, VcError> {
        match place {
            Place::Local { local } => Ok(at(&frame.locals, local.0, "LocalId")?.clone()),
            Place::Deref { ptr } => {
                let i = self.object_index(frame, ptr)?;
                Ok(self.storage.objects[i].value.clone())
            }
            Place::Index { base, index } => {
                let Val::Array(arr) = self.read_place(frame, base)? else {
                    return Err(VcError::InvalidIr("index requires array".into()));
                };
                let idx = self.eval_scalar(frame, index)?;
                let Ty::Array { elem, .. } = self.term_ty(arr) else {
                    return Err(VcError::InvalidIr("expected array term".into()));
                };
                Ok(Val::Scalar(self.intern(
                    TermOp::Select,
                    *elem.clone(),
                    vec![arr, idx],
                )))
            }
            other => Err(VcError::Unsupported(format!("load source {other:?}"))),
        }
    }

    fn write_place(&mut self, frame: &mut Frame, place: &Place, val: Val) -> Result<(), VcError> {
        match place {
            Place::Local { local } => *at_mut(&mut frame.locals, local.0, "LocalId")? = val,
            Place::Deref { ptr } => {
                let i = self.object_index(frame, ptr)?;
                self.storage.objects[i].value = val;
            }
            Place::Index { base, index } => {
                let Val::Array(arr) = self.read_place(frame, base)? else {
                    return Err(VcError::InvalidIr("index requires array".into()));
                };
                let Val::Scalar(value) = val else {
                    return Err(VcError::Unsupported("non-scalar array element".into()));
                };
                let idx = self.eval_scalar(frame, index)?;
                let updated = self.intern(
                    TermOp::Store,
                    self.term_ty(arr).clone(),
                    vec![arr, idx, value],
                );
                self.write_place(frame, base, Val::Array(updated))?;
            }
            other => return Err(VcError::Unsupported(format!("assignment target {other:?}"))),
        }
        Ok(())
    }

    fn eval_op(&mut self, op: Op, res_ty: Ty, mut args: Vec<TermId>) -> Result<TermId, VcError> {
        // Ne, Gt and Ge canonicalize to Not(Eq), and Lt or Le with swapped operands.
        let (top, ty) = match op {
            Op::Add => (TermOp::Add, res_ty),
            Op::Sub => (TermOp::Sub, res_ty),
            Op::Mul => (TermOp::Mul, res_ty),
            Op::Quo => (TermOp::Quo, res_ty),
            Op::Com => (TermOp::BitNot, res_ty),
            Op::Neg => (TermOp::Neg, res_ty),
            Op::Eq => (TermOp::Eq, Ty::Bool),
            Op::Ne => {
                let eq = self.intern(TermOp::Eq, Ty::Bool, args);
                return Ok(self.intern(TermOp::Not, Ty::Bool, vec![eq]));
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
        Ok(self.intern(top, ty, args))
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
                    at(&self.program.types, ty.0, "TypeId")?,
                    Type::Pointer { .. }
                ) =>
            {
                self.zero_val(*ty)
            }
            Operand::Const { ty, int, bool: b } => match convert_type(self.program, *ty)? {
                int_ty @ Ty::Int { .. } => {
                    let n = match int {
                        Some(s) => s.parse::<BigInt>().map_err(|e| {
                            VcError::InvalidIr(format!("invalid int constant {s:?}: {e}"))
                        })?,
                        None => BigInt::ZERO,
                    };
                    Ok(Val::Scalar(self.intern(TermOp::Int(n), int_ty, vec![])))
                }
                Ty::Bool => Ok(Val::Scalar(if *b {
                    self.true_term
                } else {
                    self.false_term
                })),
                other => Err(VcError::Unsupported(format!("constant of type {other:?}"))),
            },
        }
    }

    fn eval_scalar(&mut self, frame: &Frame, op: &Operand) -> Result<TermId, VcError> {
        match self.eval_operand(frame, op)? {
            Val::Scalar(id) | Val::Ptr(id) | Val::Array(id) => Ok(id),
            other => Err(VcError::Unsupported(format!(
                "non-scalar operand {other:?}"
            ))),
        }
    }
}

fn at<'v, T>(v: &'v [T], id: u32, what: &str) -> Result<&'v T, VcError> {
    v.get(id as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("{what} {id} out of range")))
}

fn at_mut<'v, T>(v: &'v mut [T], id: u32, what: &str) -> Result<&'v mut T, VcError> {
    v.get_mut(id as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("{what} {id} out of range")))
}

fn set_value(frame: &mut Frame, dst: ir::ValueId, val: Val) -> Result<(), VcError> {
    let slot = at_mut(&mut frame.values, dst.0, "ValueId")?;
    if slot.is_some() {
        return Err(VcError::InvalidIr(format!(
            "ValueId {} defined more than once",
            dst.0
        )));
    }
    *slot = Some(val);
    Ok(())
}

fn underlying(program: &Program, id: TypeId) -> Result<&Type, VcError> {
    match at(&program.types, id.0, "TypeId")? {
        Type::Named { underlying, .. } => at(&program.types, underlying.0, "TypeId"),
        ty => Ok(ty),
    }
}

fn convert_type(program: &Program, id: TypeId) -> Result<Ty, VcError> {
    match underlying(program, id)? {
        Type::Array { elem, .. } => {
            let elem = match underlying(program, *elem)? {
                Type::Int { bits, signed } => Ty::Int {
                    bits: *bits,
                    signed: *signed,
                },
                Type::Bool => Ty::Bool,
                other => return Err(VcError::Unsupported(format!("array element {other:?}"))),
            };
            Ok(Ty::Array {
                index: Box::new(Ty::MathInt),
                elem: Box::new(elem),
            })
        }
        Type::Int { bits, signed } => Ok(Ty::Int {
            bits: *bits,
            signed: *signed,
        }),
        Type::Bool => Ok(Ty::Bool),
        other => Err(VcError::Unsupported(format!("type {other:?}"))),
    }
}

fn to_origin(func: FuncId, o: &ir::Origin) -> Origin {
    Origin {
        func,
        stmt: o.stmt,
        span: o.span,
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
                bool: false,
            },
        });
        let vc = generate(&program, spec).unwrap();
        let assumption = vc.assumptions.last().unwrap().term;
        let term = &vc.terms[assumption.0 as usize];
        assert_eq!(term.op, TermOp::Implies);
        assert_eq!(term.args[0], vc.obligations[0].predicate);
    }

    #[test]
    fn generates_vc_for_exchange_golden() {
        let program: ir::Program = serde_json::from_str(include_str!(
            "../../../testdata/exchange/exchange.program.golden.json"
        ))
        .unwrap();
        let vc = generate(&program, &program.specs[0]).unwrap();
        assert_eq!(vc.spec, "Exchange_correct");
        assert_eq!(vc.obligations.len(), 1);
        assert_eq!(vc.obligations[0].kind, ObligationKind::Postcondition);
        assert_eq!(vc.raws.len(), 1);
        assert_eq!(vc.raws[0].binds, vec!["post_r"]);
    }

    #[test]
    fn rejects_unsupported_statements_without_panicking() {
        let program: ir::Program = serde_json::from_str(include_str!(
            "../../../internal/ir/testdata/program.golden.json"
        ))
        .unwrap();
        let err = generate(&program, &program.specs[0]).unwrap_err();
        assert!(matches!(err, VcError::Unsupported(_)));
    }
}
