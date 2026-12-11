//! Symbolic execution of a spec harness into verification conditions.

use num_bigint::BigInt;

use crate::ir::{self, CalleeKind, Func, FuncId, Op, Operand, Place, Program, Stmt, Type, TypeId};
use crate::state::{Frame, Val};
use crate::term::{Term, TermId, TermOp, TermTable, Ty};
use crate::{
    Assumption, Obligation, ObligationKind, Origin, RawId, RawSmt, VcError, VerificationConditions,
};

/// Generates verification conditions by symbolically executing the harness of `spec`.
pub fn generate(program: &Program, spec: &ir::Spec) -> Result<VerificationConditions, VcError> {
    if program.version != 1 {
        return Err(VcError::UnsupportedVersion(program.version));
    }
    if !spec.smt_defs.is_empty() {
        return Err(VcError::Unsupported("spec smt_defs".into()));
    }
    if !program.globals.is_empty() || !program.init_funcs.is_empty() {
        return Err(VcError::Unsupported("globals and init functions".into()));
    }
    let global_init = func_at(program, program.global_init)?;
    if !global_init.body.is_empty() {
        return Err(VcError::Unsupported("non-empty global_init".into()));
    }

    let mut terms = TermTable::new();
    let true_term = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
    let false_term = intern(&mut terms, TermOp::Bool(false), Ty::Bool, vec![]);

    let mut exec = Executor {
        program,
        terms,
        raws: Vec::new(),
        assumptions: Vec::new(),
        obligations: Vec::new(),
        call_stack: Vec::new(),
        true_term,
        false_term,
    };

    let results = exec.run_func(spec.harness, Vec::new(), true)?;
    if !results.is_empty() {
        return Err(VcError::InvalidIr(format!(
            "harness {} must not return values",
            spec.id
        )));
    }

    Ok(VerificationConditions {
        spec: spec.id.clone(),
        terms: exec.terms,
        raws: exec.raws,
        assumptions: exec.assumptions,
        obligations: exec.obligations,
    })
}

struct Executor<'a> {
    program: &'a Program,
    terms: TermTable,
    raws: Vec<RawSmt>,
    assumptions: Vec<Assumption>,
    obligations: Vec<Obligation>,
    call_stack: Vec<FuncId>,
    true_term: TermId,
    false_term: TermId,
}

impl<'a> Executor<'a> {
    fn intern(&mut self, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
        intern(&mut self.terms, op, ty, args)
    }

    fn term_ty(&self, id: TermId) -> Result<&Ty, VcError> {
        self.terms
            .get_index(id.0 as usize)
            .map(|t| &t.ty)
            .ok_or_else(|| VcError::InvalidIr(format!("TermId {} out of range", id.0)))
    }

    fn zero_val(&mut self, ty_id: TypeId) -> Result<Val, VcError> {
        match convert_type(self.program, ty_id)? {
            ty @ Ty::Int { .. } => {
                let z = self.intern(TermOp::Int(BigInt::ZERO), ty, vec![]);
                Ok(Val::Scalar(z))
            }
            Ty::Bool => Ok(Val::Scalar(self.false_term)),
            other => Err(VcError::Unsupported(format!("zero value for {other:?}"))),
        }
    }

    fn run_func(
        &mut self,
        func_id: FuncId,
        args: Vec<Val>,
        is_harness: bool,
    ) -> Result<Vec<Val>, VcError> {
        if self.call_stack.contains(&func_id) {
            return Err(VcError::Unsupported("recursive function call".into()));
        }
        let func = func_at(self.program, func_id)?;
        if func.recv.is_some() {
            return Err(VcError::Unsupported(format!(
                "method receiver on {}",
                func.name
            )));
        }
        if args.len() != func.params.len() {
            return Err(VcError::InvalidIr(format!(
                "call to {}: got {} args, expected {}",
                func.name,
                args.len(),
                func.params.len()
            )));
        }

        let mut locals = Vec::with_capacity(func.locals.len());
        for loc in &func.locals {
            locals.push(Some(self.zero_val(loc.ty)?));
        }
        for (&param_id, arg) in func.params.iter().zip(args) {
            let slot = locals.get_mut(param_id.0 as usize).ok_or_else(|| {
                VcError::InvalidIr(format!(
                    "param LocalId {} out of range in {}",
                    param_id.0, func.name
                ))
            })?;
            *slot = Some(arg);
        }

        let mut frame = Frame {
            func: func_id,
            locals,
            values: vec![None; func.values.len()],
            call_guard: self.true_term,
            path: self.true_term,
            returned: self.false_term,
            panicked: self.false_term,
            broke: self.false_term,
            continued: self.false_term,
            jumped: vec![None; func.labels as usize],
            results: Vec::new(),
        };

        self.call_stack.push(func_id);
        let exec_res = self.exec_block(func_id, func, &mut frame, is_harness);
        self.call_stack.pop();
        exec_res?;

        if !func.results.is_empty() && frame.returned != self.true_term {
            return Err(VcError::InvalidIr(format!(
                "function {} finished without returning",
                func.name
            )));
        }
        Ok(frame.results)
    }

    fn exec_block(
        &mut self,
        func_id: FuncId,
        func: &Func,
        frame: &mut Frame,
        is_harness: bool,
    ) -> Result<(), VcError> {
        for stmt in &func.body {
            if frame.returned == self.true_term {
                break;
            }
            self.exec_stmt(func_id, func, frame, stmt, is_harness)?;
        }
        Ok(())
    }

    fn exec_stmt(
        &mut self,
        func_id: FuncId,
        func: &Func,
        frame: &mut Frame,
        stmt: &Stmt,
        is_harness: bool,
    ) -> Result<(), VcError> {
        match stmt {
            Stmt::Assign { dst, src, .. } => {
                let val = self.eval_operand(frame, src)?;
                match dst {
                    Place::Local { local } => {
                        let slot = frame.locals.get_mut(local.0 as usize).ok_or_else(|| {
                            VcError::InvalidIr(format!("LocalId {} out of range", local.0))
                        })?;
                        *slot = Some(val);
                        Ok(())
                    }
                    other => Err(VcError::Unsupported(format!("assignment target {other:?}"))),
                }
            }

            Stmt::Load { dst, src, .. } => {
                let val = match src {
                    Place::Local { local } => frame
                        .locals
                        .get(local.0 as usize)
                        .and_then(Option::as_ref)
                        .cloned()
                        .ok_or_else(|| {
                            VcError::InvalidIr(format!("uninitialized LocalId {}", local.0))
                        })?,
                    other => return Err(VcError::Unsupported(format!("load source {other:?}"))),
                };
                set_value(frame, *dst, val)
            }

            Stmt::Eval {
                dst, op, args, ty, ..
            } => {
                let res_ty = convert_type(self.program, *ty)?;
                let mut term_args = Vec::with_capacity(args.len());
                for arg in args {
                    term_args.push(self.eval_scalar(frame, arg)?);
                }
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
                let mut arg_vals = Vec::with_capacity(args.len());
                for arg in args {
                    arg_vals.push(self.eval_operand(frame, arg)?);
                }
                let results = self.run_func(callee.func, arg_vals, false)?;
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

            Stmt::Raw {
                origin,
                dst,
                text,
                binds,
            } => {
                if !is_harness {
                    return Err(VcError::InvalidIr("Raw statement outside harness".into()));
                }
                let dst_ty_id = *func
                    .values
                    .get(dst.0 as usize)
                    .ok_or_else(|| VcError::InvalidIr(format!("ValueId {} out of range", dst.0)))?;
                let dst_ty = convert_type(self.program, dst_ty_id)?;

                let mut bind_names = Vec::with_capacity(binds.len());
                let mut bind_terms = Vec::with_capacity(binds.len());
                for b in binds {
                    bind_names.push(b.name.clone());
                    bind_terms.push(self.eval_scalar(frame, &b.val)?);
                }

                let raw_id = RawId(self.raws.len() as u32);
                self.raws.push(RawSmt {
                    text: text.clone(),
                    binds: bind_names,
                    origin: to_origin(func_id, origin),
                });
                let tid = self.intern(TermOp::Raw(raw_id), dst_ty, bind_terms);
                set_value(frame, *dst, Val::Scalar(tid))
            }

            Stmt::Assert { origin, cond } => {
                if !is_harness {
                    return Err(VcError::InvalidIr(
                        "Assert statement outside harness".into(),
                    ));
                }
                let pred = self.eval_scalar(frame, cond)?;
                if *self.term_ty(pred)? != Ty::Bool {
                    return Err(VcError::InvalidIr("Assert condition is not Bool".into()));
                }
                self.obligations.push(Obligation {
                    kind: ObligationKind::Postcondition,
                    guard: frame.path,
                    predicate: pred,
                    origin: to_origin(func_id, origin),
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
                let mut out = Vec::with_capacity(vals.len());
                for v in vals {
                    out.push(self.eval_operand(frame, v)?);
                }
                frame.results = out;
                frame.returned = self.true_term;
                Ok(())
            }

            other => Err(VcError::Unsupported(format!(
                "statement {}",
                stmt_name(other)
            ))),
        }
    }

    fn eval_op(&mut self, op: Op, res_ty: Ty, args: Vec<TermId>) -> Result<TermId, VcError> {
        match op {
            Op::Add => Ok(self.intern(TermOp::Add, res_ty, args)),
            Op::Sub => Ok(self.intern(TermOp::Sub, res_ty, args)),
            Op::Mul => Ok(self.intern(TermOp::Mul, res_ty, args)),
            Op::Neg => Ok(self.intern(TermOp::Neg, res_ty, args)),
            Op::Eq => Ok(self.intern(TermOp::Eq, Ty::Bool, args)),
            Op::Ne => {
                let eq = self.intern(TermOp::Eq, Ty::Bool, args);
                Ok(self.intern(TermOp::Not, Ty::Bool, vec![eq]))
            }
            Op::Lt => Ok(self.intern(TermOp::Lt, Ty::Bool, args)),
            Op::Le => Ok(self.intern(TermOp::Le, Ty::Bool, args)),
            Op::Gt => {
                let [a, b] = <[TermId; 2]>::try_from(args)
                    .map_err(|_| VcError::InvalidIr("Gt expects 2 operands".into()))?;
                Ok(self.intern(TermOp::Lt, Ty::Bool, vec![b, a]))
            }
            Op::Ge => {
                let [a, b] = <[TermId; 2]>::try_from(args)
                    .map_err(|_| VcError::InvalidIr("Ge expects 2 operands".into()))?;
                Ok(self.intern(TermOp::Le, Ty::Bool, vec![b, a]))
            }
            Op::Not => Ok(self.intern(TermOp::Not, Ty::Bool, args)),
            other => Err(VcError::Unsupported(format!("eval op {other:?}"))),
        }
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
            Val::Scalar(id) => Ok(id),
            other => Err(VcError::Unsupported(format!(
                "non-scalar operand {other:?}"
            ))),
        }
    }
}

fn intern(terms: &mut TermTable, op: TermOp, ty: Ty, args: Vec<TermId>) -> TermId {
    let (idx, _) = terms.insert_full(Term { op, ty, args });
    TermId(idx as u32)
}

fn set_value(frame: &mut Frame, dst: ir::ValueId, val: Val) -> Result<(), VcError> {
    let slot = frame
        .values
        .get_mut(dst.0 as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("ValueId {} out of range", dst.0)))?;
    if slot.is_some() {
        return Err(VcError::InvalidIr(format!(
            "ValueId {} defined more than once",
            dst.0
        )));
    }
    *slot = Some(val);
    Ok(())
}

fn func_at(program: &Program, id: FuncId) -> Result<&Func, VcError> {
    program
        .funcs
        .get(id.0 as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("FuncId {} out of range", id.0)))
}

fn convert_type(program: &Program, id: TypeId) -> Result<Ty, VcError> {
    let ir_ty = program
        .types
        .get(id.0 as usize)
        .ok_or_else(|| VcError::InvalidIr(format!("TypeId {} out of range", id.0)))?;
    match ir_ty {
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
