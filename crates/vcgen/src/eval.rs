//! Evaluate an IR expression against a read-only frame. The caller binds the result.

use std::collections::HashMap;

use num_bigint::BigInt;
use tminus_ir::ir::{Op, Operand, StmtOrigin, Type, TypeId};
use tminus_ir::term::{TermId, TermOp, Ty};
use tminus_ir::{Assumption, CallAssumptionKind};

use crate::exec::Executor;
use crate::slice::SliceHeader;
use crate::state::{Frame, Val};
use crate::term::{FALSE, GO_INT, TRUE};
use crate::value::IfaceBox;
use crate::{VcError, term_ty};

impl Executor<'_> {
    pub(crate) fn eval(
        &mut self,
        frame: &Frame,
        op: Op,
        args: &[Operand],
        ty: TypeId,
        origin: &StmtOrigin,
        active: TermId,
    ) -> Result<Val, VcError> {
        match op {
            Op::Add if matches!(self.program.underlying(ty)?, Type::String) => {
                let [a, b] = args else {
                    return invalid_ir!("string addition expects two operands");
                };
                let x = self.eval_scalar(frame, a)?;
                let y = self.eval_scalar(frame, b)?;
                let (value, assumption) = self.terms.string_concat(x, y);
                if active != FALSE
                    && let Some(name) = assumption
                {
                    self.reports.record_call_assumption(
                        &self.program.files,
                        &frame.to_origin(origin),
                        CallAssumptionKind::Uninterpreted,
                        (name, None),
                        None,
                    );
                }
                Ok(Val::Scalar(value))
            }
            Op::Slice => self.eval_slice(frame, args, ty, active),
            Op::StrIndex => {
                let [base, idx] = args else {
                    return invalid_ir!("str_index expects two arguments");
                };
                let s = self.eval_scalar(frame, base)?;
                let i = self.eval_scalar(frame, idx)?;
                Ok(Val::Scalar(self.terms.string_index(s, i)))
            }
            Op::Len | Op::Cap => {
                let [arg] = args else {
                    return invalid_ir!("{op:?} expects one argument");
                };
                if term_ty(self.program, ty)? != GO_INT {
                    return invalid_ir!("{op:?} requires int result");
                }
                match (op, self.eval_operand(frame, arg)?) {
                    (Op::Len, Val::Slice(s)) => Ok(Val::Scalar(s.len)),
                    (Op::Cap, Val::Slice(s)) => Ok(Val::Scalar(s.cap)),
                    (Op::Len, Val::Scalar(s)) => {
                        let (length, constraint) = self.terms.scalar_len(s)?;
                        if let Some(term) = constraint {
                            self.assumptions.push(Assumption {
                                term,
                                origin: frame.to_origin(origin),
                            });
                        }
                        Ok(Val::Scalar(length))
                    }
                    _ => invalid_ir!("invalid {op:?} operand"),
                }
            }
            Op::Panicked if frame.func == self.spec.harness => {
                Ok(Val::Scalar(self.explicit_panic.unwrap_or(FALSE)))
            }
            Op::Panicked => invalid_ir!("panicked outside harness"),
            Op::TypeIs | Op::TypeAssert => self.eval_type_test(frame, op, args, ty, origin),
            Op::Convert if matches!(self.program.underlying(ty)?, Type::Interface { .. }) => {
                self.box_interface(frame, args, origin)
            }
            _ => self.eval_scalar_op(frame, op, args, ty).map(Val::Scalar),
        }
    }

    fn eval_slice(
        &mut self,
        frame: &Frame,
        args: &[Operand],
        ty: TypeId,
        active: TermId,
    ) -> Result<Val, VcError> {
        let [base, lo, hi] = args else {
            return invalid_ir!("slice arity");
        };
        if active == FALSE {
            return self.zero_val(ty);
        }
        let lo = self.slice_bound(frame, lo)?;
        let hi = self.slice_bound(frame, hi)?;
        let base_val = self.eval_operand(frame, base)?;
        if let Val::Scalar(s) = base_val
            && matches!(self.program.underlying(ty)?, Type::String)
        {
            return Ok(Val::Scalar(self.terms.string_slice(s, lo, hi)));
        }
        let parent = match base_val {
            Val::Slice(parent) => parent,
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
                let backing = self.object_candidates(id, ty)?;
                let cap = self.terms.int_lit((*len).into(), GO_INT);
                SliceHeader::new(&mut self.terms, backing, cap, cap)
            }
        };
        Ok(Val::Slice(parent.reslice(&mut self.terms, lo, hi)))
    }

    fn eval_type_test(
        &mut self,
        frame: &Frame,
        op: Op,
        args: &[Operand],
        ty: TypeId,
        origin: &StmtOrigin,
    ) -> Result<Val, VcError> {
        let [receiver] = args else {
            return invalid_ir!("type assertion arity");
        };
        let Val::Iface { tag, payload } = self.eval_operand(frame, receiver)? else {
            return invalid_ir!("expected interface");
        };
        self.reports
            .record_implementors(self.program, ty, &frame.to_origin(origin))?;
        let matches = self.tag_matches(tag, ty)?;
        if op == Op::TypeIs {
            return Ok(Val::Scalar(matches));
        }
        let zero = self.zero_val(ty)?;
        if matches == FALSE {
            return Ok(zero);
        }
        let val = if matches!(zero, Val::Iface { .. }) {
            Val::Iface { tag, payload }
        } else {
            self.unbox(payload, ty)?
        };
        Val::mux(&mut self.terms, matches, &val, &zero)
    }

    fn box_interface(
        &mut self,
        frame: &Frame,
        args: &[Operand],
        origin: &StmtOrigin,
    ) -> Result<Val, VcError> {
        let [arg] = args else {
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
                self.ifaces.boxes.push(IfaceBox {
                    values: HashMap::from([(source, val)]),
                    creation: None,
                    witness: None,
                });
                Val::Iface {
                    tag: self.terms.math_int(source.0 + 1),
                    payload: self.terms.math_int(self.ifaces.boxes.len()),
                }
            }
        };
        Ok(value)
    }

    fn eval_scalar_op(
        &mut self,
        frame: &Frame,
        op: Op,
        args: &[Operand],
        ty: TypeId,
    ) -> Result<TermId, VcError> {
        if matches!(op, Op::Eq | Op::Ne) {
            let mut zero_size = false;
            let mut nil = false;
            for arg in args {
                if let Type::Pointer { zero_size: z, .. } =
                    self.program.underlying(self.operand_type(frame, arg)?)?
                {
                    zero_size |= z;
                    nil |= matches!(arg, Operand::Const { .. });
                }
            }
            if zero_size && !nil {
                return unsupported!("comparison of pointers to zero-size type");
            }
        }
        let res_ty = term_ty(self.program, ty)?;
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
            if op == Op::Eq {
                equal
            } else {
                self.terms.not(equal)
            }
        } else {
            self.terms.eval_op(op, res_ty, term_args)?
        };
        Ok(tid)
    }
}
