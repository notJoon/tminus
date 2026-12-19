//! Function calls, abstract/opaque boundaries, `copy`/`make` builtins, and `math/bits` intrinsics.

use std::collections::HashSet;

use num_bigint::BigInt;
use tminus_ir::ir::{
    BindRole, Callee, CalleeKind, ContractId, Func, FuncId, Operand, StmtId, StmtOrigin, TrapKind,
    Type, TypeId, ValueId,
};
use tminus_ir::term::{TermId, TermOp, Ty, int_range};
use tminus_ir::{
    Assumption, CallAssumptionKind, ContractWitness, IrError, Origin, RawBind, WitnessScope,
};

use crate::exec::{Executor, MAX_INLINE_DEPTH};
use crate::slice::SliceHeader;
use crate::state::{Frame, Val};
use crate::term::{FALSE, GO_INT, TRUE};
use crate::value::{Choice, CreationContext};
use crate::{VcError, at, term_ty};

// Dispatch bodies are shared, but inline-depth accounting follows source call sites.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ActiveCall {
    Function(FuncId),
    Dispatch(FuncId, StmtId),
}

impl<'a> Executor<'a> {
    /// Dispatches `make`/`copy`, `math/bits` intrinsics, abstract/cutoff boundaries, or inlined calls.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn exec_call(
        &mut self,
        func: &Func,
        frame: &mut Frame,
        dsts: &[ValueId],
        callee: &'a Callee,
        args: &[Operand],
        origin: &'a StmtOrigin,
        active: TermId,
    ) -> Result<(), VcError> {
        if callee.kind == CalleeKind::Builtin && callee.name == "make" {
            let [result] = dsts else {
                return invalid_ir!("make arity");
            };
            if args.is_empty() || args.len() > 2 {
                return invalid_ir!("make arity");
            }
            let slice_ty_id = func.value_ty(*result)?;
            let Type::Slice { elem } = self.program.underlying(slice_ty_id)? else {
                return invalid_ir!("make requires slice result");
            };
            if active == FALSE {
                let nil = self.zero_val(slice_ty_id)?;
                return self.set_value(frame, *result, nil);
            }
            let len = self.slice_bound(frame, &args[0])?;
            let cap = if args.len() == 2 {
                self.slice_bound(frame, &args[1])?
            } else {
                len
            };
            let arr = self.empty_slice_array(*elem)?;
            let obj_idx = self
                .storage
                .alloc_backing(*elem, Val::Array(arr), cap, false);
            let slice = SliceHeader::new(&mut self.terms, vec![(obj_idx, TRUE)], len, cap);
            return self.set_value(frame, *result, Val::Slice(slice));
        }

        if callee.kind == CalleeKind::Builtin && callee.name == "copy" {
            let ([d, s], [result]) = (args, dsts) else {
                return invalid_ir!("copy arity");
            };
            let (Val::Slice(dst), Val::Slice(src)) =
                (self.eval_operand(frame, d)?, self.eval_operand(frame, s)?)
            else {
                return invalid_ir!("copy requires slices");
            };
            if term_ty(self.program, func.value_ty(*result)?)? != GO_INT {
                return invalid_ir!("copy requires int result");
            }
            let count = dst.copy_from(&mut self.terms, &mut self.storage, &src, active)?;
            return self.set_value(frame, *result, Val::Scalar(count));
        }

        if callee.kind == CalleeKind::Intrinsic {
            let operands = args
                .iter()
                .map(|a| self.eval_scalar(frame, a))
                .collect::<Result<Vec<_>, _>>()?;
            let values = self.bits(&callee.name, &operands, frame, origin, active)?;
            if values.len() != dsts.len() {
                return invalid_ir!("intrinsic result arity");
            }
            for (&dst, v) in dsts.iter().zip(values) {
                self.set_value(frame, dst, Val::Scalar(v))?;
            }
            return Ok(());
        }

        let mut exceeded_limit = None;
        if callee.kind == CalleeKind::Iface {
            let Type::Interface {
                methods,
                exceeded_limit: limit,
                ..
            } = self.program.underlying(callee.iface)?
            else {
                return invalid_ir!("expected interface receiver");
            };
            let index = callee
                .method
                .ok_or_else(|| IrError::InvalidIr("missing interface method".into()))?;
            let method = methods
                .iter()
                .find(|m| m.index == index)
                .ok_or_else(|| IrError::InvalidIr("unknown interface method".into()))?;
            if args.len() != method.params.len() + 1 || dsts.len() != method.results.len() {
                return invalid_ir!("interface method arity");
            }
            exceeded_limit = (*limit > 0).then_some(*limit);
        }

        let boundary = match callee.kind {
            CalleeKind::Iface if callee.func.0 == 0 => Some((
                CallAssumptionKind::InterfaceSummary { exceeded_limit },
                callee.name.as_str(),
                callee.contract,
            )),
            CalleeKind::Extern => Some((
                CallAssumptionKind::Extern,
                callee.name.as_str(),
                callee.contract,
            )),
            CalleeKind::Func => {
                let target = self.program.func(callee.func)?;
                if let Some(&kind) = self.opaque.get(target.name.as_str()) {
                    Some((kind, target.name.as_str(), target.contract))
                } else if self
                    .call_counts
                    .get(&ActiveCall::Function(callee.func))
                    .copied()
                    .unwrap_or(0)
                    > self.spec.recursion_depth.unwrap_or(2)
                {
                    Some((
                        CallAssumptionKind::RecursionCutoff,
                        target.name.as_str(),
                        target.contract,
                    ))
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
            return unsupported!("callee kind {:?}", callee.kind);
        }

        // The harness calls the first source function at depth zero.
        if self.call_counts.len() > MAX_INLINE_DEPTH + 1 {
            let location = if let Some(span) = frame.dispatch_span.or(origin.span) {
                let file = at(&self.program.files, span.file.0, "file")?;
                format!("{}:{}:{}", file.path, span.line, span.col)
            } else {
                func.name.clone()
            };
            return unsupported!("{location}: maximum inline depth {MAX_INLINE_DEPTH} exceeded");
        }

        let arg_vals = args
            .iter()
            .map(|arg| self.eval_operand(frame, arg))
            .collect::<Result<Vec<_>, _>>()?;
        let completed = self.run_func(
            callee.func,
            arg_vals,
            active,
            (callee.kind == CalleeKind::Iface).then_some((frame.func, origin)),
        )?;
        frame.panicked = self.terms.or(frame.panicked, completed.panicked);
        frame.unsupported = self.terms.or(frame.unsupported, completed.unsupported);
        frame.exhausted = self.terms.or(frame.exhausted, completed.exhausted);
        let results = completed.results;
        if results.len() != dsts.len() {
            return invalid_ir!(
                "call returned {} values into {} destinations",
                results.len(),
                dsts.len()
            );
        }
        let mut results = results.into_iter();
        self.bind_results(frame, dsts, active, |_, _| Ok(results.next().unwrap()))
    }

    /// Writes call results to `dsts`, muxing zero values on panicking `allow_panic` harness paths.
    fn bind_results(
        &mut self,
        frame: &mut Frame,
        dsts: &[ValueId],
        active: TermId,
        mut result: impl FnMut(&mut Self, TypeId) -> Result<Val, VcError>,
    ) -> Result<(), VcError> {
        let func = self.program.func(frame.func)?;
        for &dst in dsts {
            let ty = func.value_ty(dst)?;
            let value = if active == FALSE {
                self.zero_val(ty)?
            } else {
                let value = result(self, ty)?;
                if self.spec.allow_panic
                    && frame.func == self.spec.harness
                    && frame.panicked != FALSE
                {
                    let zero = self.zero_val(ty)?;
                    Val::mux(&mut self.terms, frame.panicked, &zero, &value)?
                } else {
                    value
                }
            };
            self.set_value(frame, dst, value)?;
        }
        Ok(())
    }

    /// Models a non-inlined call via fresh/uninterpreted results, call assumptions, and contract predicates.
    fn abstract_call(
        &mut self,
        frame: &mut Frame,
        args: &[Operand],
        dsts: &[ValueId],
        (kind, name, target, contract): (CallAssumptionKind, &'a str, FuncId, Option<ContractId>),
        origin: &'a StmtOrigin,
        active: TermId,
    ) -> Result<(), VcError> {
        let site = frame.to_origin(origin);
        let loc = site.location(&self.program.files);
        let kind_name = kind.as_str();
        let suffix = format!(" at {loc}");
        let inputs = if kind == CallAssumptionKind::OpaqueFunction && active != FALSE {
            let mut inputs = Vec::new();
            for arg in args {
                let ty = self.operand_type(frame, arg)?;
                let val = self.eval_operand(frame, arg)?;
                self.struct_leaves(ty, &val, &mut inputs, Some(&mut Vec::new()))
                    .map_err(|e| VcError::Unsupported(format!("{loc}: {kind_name} {name}: {e}")))?;
            }
            Some(inputs)
        } else {
            None
        };
        let creation = CreationContext {
            origin: site.clone(),
            call: Some((kind, name)),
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
            let value = exec.choose_val(id, choice, &creation)?;
            exec.record_value(
                WitnessScope::Reachable,
                &format!("{kind_name} {name} result{index}"),
                &suffix,
                active,
                id,
                &value,
            )?;
            index += 1;
            Ok(value)
        })?;
        if active == FALSE {
            return Ok(());
        }
        self.reports.record_call_assumption(
            &self.program.files,
            &site,
            kind,
            (name, contract),
            None,
        );
        if let Some(id) = contract {
            self.apply_contract(frame, args, dsts, (name, id), &site, active)?;
        }
        Ok(())
    }

    fn apply_contract(
        &mut self,
        frame: &Frame,
        args: &[Operand],
        dsts: &[ValueId],
        (name, id): (&'a str, ContractId),
        site: &Origin,
        active: TermId,
    ) -> Result<(), VcError> {
        let Some(predicates) = self.spec.contracts.get(&id) else {
            return Ok(());
        };
        // Project each referenced operand once, even when several predicates use it.
        let symbols: HashSet<_> = predicates.iter().flat_map(|p| p.symbols.iter()).collect();
        let mut operands = Vec::new();
        let mut bind = |role, sym: String, operand: &Operand| -> Result<(), VcError> {
            if symbols.contains(&sym) {
                let term = self.binding(frame, operand, &sym)?;
                operands.push((role, sym, term));
            }
            Ok(())
        };
        for (i, arg) in args.iter().enumerate() {
            bind(BindRole::Argument, format!("arg{i}"), arg)?;
        }
        for (i, &dst) in dsts.iter().enumerate() {
            bind(
                BindRole::Result,
                format!("result{i}"),
                &Operand::Value { id: dst },
            )?;
        }
        for p in predicates {
            let mut bindings = Vec::with_capacity(operands.len() + p.literals.len());
            let mut results = Vec::new();
            for (role, sym, term) in &operands {
                let referenced = p.symbols.contains(sym);
                if referenced && *role == BindRole::Result {
                    results.push(*term);
                }
                let bind = RawBind {
                    ty: None,
                    name: sym.clone(),
                    role: *role,
                    referenced,
                };
                bindings.push((bind, *term));
            }
            for lit in &p.literals {
                let term = self.terms.string_literal(&lit.string_hex)?;
                let bind = RawBind {
                    ty: None,
                    name: lit.name.clone(),
                    role: BindRole::Literal,
                    referenced: true,
                };
                bindings.push((bind, term));
            }
            let predicate = self.raw_term(site.clone(), &p.text, Ty::Bool, bindings);
            self.reports
                .applied_contracts
                .entry(id)
                .or_default()
                .extend(
                    results
                        .into_iter()
                        .map(|result| ContractWitness { result, predicate }),
                );
            self.assumptions.push(Assumption {
                term: self.terms.implies(active, predicate),
                origin: site.clone(),
            });
            self.reports.record_call_assumption(
                &self.program.files,
                site,
                CallAssumptionKind::Contract,
                (name, Some(id)),
                Some(&p.text),
            );
        }
        Ok(())
    }

    /// Encodes `math/bits` intrinsics and their safety checks over `MathInt`.
    fn bits(
        &mut self,
        name: &str,
        args: &[TermId],
        frame: &mut Frame,
        origin: &StmtOrigin,
        active: TermId,
    ) -> Result<Vec<TermId>, VcError> {
        let width: u16 = match name {
            "bits.Len8" | "bits.LeadingZeros8" => 8,
            "bits.Len16" | "bits.LeadingZeros16" => 16,
            "bits.Div32" | "bits.Len32" | "bits.LeadingZeros32" => 32,
            _ => 64,
        };
        let word = Ty::Int {
            bits: width,
            signed: false,
        };
        let (modulus, _) = int_range(width).expect("intrinsic width is nonzero");
        let modulus = self.terms.math_int(modulus);
        let zero = self.terms.int_lit(0.into(), word.clone());
        let one = self.terms.int_lit(1.into(), word.clone());
        match (name, args) {
            ("bits.Add64" | "bits.Sub64", &[x, y, c]) => {
                let invalid = self.terms.lt(one, c);
                self.trap(frame, origin, active, TrapKind::BitsCarry, invalid);
                let add = name == "bits.Add64";
                let op = if add { TermOp::Add } else { TermOp::Sub };
                let xy = self.terms.intern(op.clone(), Ty::MathInt, [x, y]);
                let raw = self.terms.intern(op, Ty::MathInt, [xy, c]);
                let (flag, fixed) = if add {
                    (
                        self.terms.le(modulus, raw),
                        self.terms.intern(TermOp::Sub, Ty::MathInt, [raw, modulus]),
                    )
                } else {
                    (
                        self.terms.lt(raw, zero),
                        self.terms.intern(TermOp::Add, Ty::MathInt, [raw, modulus]),
                    )
                };
                let unknown_word = self.terms.fresh_var(word.clone());
                self.assume_domain(unknown_word, frame.to_origin(origin))?;
                let unknown_flag = self.terms.fresh_var(Ty::Bool);
                let sum = self.terms.intern(TermOp::Ite, word, [flag, fixed, raw]);
                let flag = self.terms.ite(invalid, unknown_flag, flag);
                Ok(vec![
                    self.terms.ite(invalid, unknown_word, sum),
                    self.terms.ite(flag, one, zero),
                ])
            }
            ("bits.Mul64", &[x, y]) => {
                let prod = self.terms.intern(TermOp::Mul, Ty::MathInt, [x, y]);
                Ok(vec![
                    self.terms
                        .intern(TermOp::Quo, word.clone(), [prod, modulus]),
                    self.terms.intern(TermOp::Convert, word, [prod]),
                ])
            }
            ("bits.Div64" | "bits.Div32", &[hi, lo, d]) => {
                let div_zero = self.terms.eq(d, zero);
                let high_ge_d = self.terms.le(d, hi);
                let nonzero = self.terms.not(div_zero);
                let overflow = self.terms.and(nonzero, high_ge_d);
                self.trap(frame, origin, active, TrapKind::DivZero, div_zero);
                self.trap(frame, origin, active, TrapKind::Div64Overflow, overflow);
                let high = self.terms.intern(TermOp::Mul, Ty::MathInt, [hi, modulus]);
                let num = self.terms.intern(TermOp::Add, Ty::MathInt, [high, lo]);
                Ok(vec![
                    self.terms.intern(TermOp::Quo, word.clone(), [num, d]),
                    self.terms.intern(TermOp::Rem, word, [num, d]),
                ])
            }
            (
                "bits.Len"
                | "bits.Len8"
                | "bits.Len16"
                | "bits.Len32"
                | "bits.Len64"
                | "bits.LeadingZeros"
                | "bits.LeadingZeros8"
                | "bits.LeadingZeros16"
                | "bits.LeadingZeros32"
                | "bits.LeadingZeros64",
                &[x],
            ) => {
                let width_lit = self.terms.int_lit(BigInt::from(width), GO_INT);
                let mut len = width_lit;
                for k in (0..width).rev() {
                    let threshold = self.terms.math_int(BigInt::from(1u8) << k);
                    let below = self.terms.lt(x, threshold);
                    let val = self.terms.int_lit(BigInt::from(k), GO_INT);
                    len = self.terms.ite(below, val, len);
                }
                if name.starts_with("bits.LeadingZeros") {
                    len = self.terms.intern(TermOp::Sub, GO_INT, [width_lit, len]);
                }
                Ok(vec![len])
            }
            _ => invalid_ir!("unknown intrinsic or arity {name}"),
        }
    }
}
