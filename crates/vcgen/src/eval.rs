//! Evaluate an IR expression against a read-only frame. The caller binds the result.
use crate::exec::Executor;
use crate::ir::{self, Op, Operand, Type, TypeId};
use crate::slice::SliceHeader;
use crate::state::{Frame, Val};
use crate::term::{FALSE, GO_INT, TRUE, TermId, TermOp, Ty};
use crate::value::IfaceBox;
use crate::{Assumption, VcError};
use num_bigint::BigInt;
use std::collections::HashMap;

impl Executor<'_> {
    pub(crate) fn eval(
        &mut self,
        frame: &Frame,
        op: Op,
        args: &[Operand],
        ty: TypeId,
        origin: &ir::Origin,
        active: TermId,
    ) -> Result<Val, VcError> {
        match op {
            Op::Add if matches!(self.program.underlying(ty)?, Type::String) => {
                let [a, b] = args else {
                    return invalid_ir!("string addition expects two operands");
                };
                let x = self.eval_scalar(frame, a)?;
                let y = self.eval_scalar(frame, b)?;
                if let Some(value) = self.terms.fold_string_concat(x, y) {
                    return Ok(Val::Scalar(value));
                }
                const CONCAT: &str = "$str_concat";
                if active != FALSE {
                    let site = frame.to_origin(origin);
                    self.record_call_assumption(
                        &site.location(&self.program.files),
                        "uninterpreted",
                        (CONCAT, None),
                        None,
                        None,
                        &site,
                    );
                }
                Ok(Val::Scalar(self.terms.intern(
                    TermOp::Apply(CONCAT.into()),
                    Ty::Str,
                    [x, y],
                )))
            }
            Op::Slice => self.eval_slice(frame, args, ty, active),
            Op::Len | Op::Cap => {
                let [arg] = args else {
                    return invalid_ir!("{op:?} expects one argument");
                };
                if self.program.term_ty(ty)? != GO_INT {
                    return invalid_ir!("{op:?} requires int result");
                }
                match (op, self.eval_operand(frame, arg)?) {
                    (Op::Len, Val::Slice(s)) => Ok(Val::Scalar(s.len)),
                    (Op::Cap, Val::Slice(s)) => Ok(Val::Scalar(s.cap)),
                    (Op::Len, Val::Scalar(s)) if *self.terms.ty(s) == Ty::Str => {
                        let (length, constraint) = self.terms.string_len(s);
                        if let Some(term) = constraint {
                            self.assumptions.push(Assumption {
                                term,
                                origin: frame.to_origin(origin),
                            });
                        }
                        Ok(Val::Scalar(length))
                    }
                    (Op::Len, Val::Scalar(x)) if matches!(self.terms.ty(x), Ty::Sort(_)) => {
                        let sort_name = match self.terms.ty(x) {
                            Ty::Sort(name) => name.clone(),
                            _ => unreachable!(),
                        };
                        let fn_name = format!("$ext_len_{sort_name}");
                        let len = self.terms.intern(TermOp::Apply(fn_name), GO_INT, [x]);
                        let zero = self.terms.int_lit(0.into(), GO_INT);
                        let max = self.terms.int_lit(i64::MAX.into(), GO_INT);
                        let non_neg = self.terms.intern(TermOp::Le, Ty::Bool, [zero, len]);
                        let bounded = self.terms.intern(TermOp::Le, Ty::Bool, [len, max]);
                        let nil_val = self.terms.intern(
                            TermOp::Var(format!("$nil_{sort_name}")),
                            Ty::Sort(sort_name),
                            [],
                        );
                        let is_nil = self.terms.eq(x, nil_val);
                        let zero_len = self.terms.eq(len, zero);
                        let nil_zero =
                            self.terms
                                .intern(TermOp::Implies, Ty::Bool, [is_nil, zero_len]);
                        let in_range = self.terms.and(non_neg, bounded);
                        let term = self.terms.and(in_range, nil_zero);
                        self.assumptions.push(Assumption {
                            term,
                            origin: frame.to_origin(origin),
                        });
                        Ok(Val::Scalar(len))
                    }
                    _ => invalid_ir!("invalid {op:?} operand"),
                }
            }
            Op::Panicked if frame.func == self.spec.harness => Ok(Val::Scalar(self.explicit_panic)),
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
        let parent = match self.eval_operand(frame, base)? {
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
        let slice = parent.reslice(&mut self.terms, lo, hi);

        Ok(Val::Slice(slice))
    }

    fn eval_type_test(
        &mut self,
        frame: &Frame,
        op: Op,
        args: &[Operand],
        ty: TypeId,
        origin: &ir::Origin,
    ) -> Result<Val, VcError> {
        let [receiver] = args else {
            return invalid_ir!("type assertion arity");
        };
        let Val::Iface { tag, payload } = self.eval_operand(frame, receiver)? else {
            return invalid_ir!("expected interface");
        };
        self.record_implementors(ty, &frame.to_origin(origin))?;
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
        origin: &ir::Origin,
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

        Ok(value)
    }

    fn eval_scalar_op(
        &mut self,
        frame: &Frame,
        op: Op,
        args: &[Operand],
        ty: TypeId,
    ) -> Result<TermId, VcError> {
        let res_ty = self.program.term_ty(ty)?;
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
