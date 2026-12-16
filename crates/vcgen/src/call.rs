//! Function calls, abstract/opaque boundaries, `copy` builtin, and `math/bits` intrinsics.

use std::collections::HashSet;

use num_bigint::BigInt;

use crate::exec::{Executor, MAX_INLINE_DEPTH};
use crate::ir::{
    self, BindRole, Callee, CalleeKind, ContractId, Func, FuncId, Operand, TrapKind, Type, TypeId,
    ValueId,
};
use crate::state::{Frame, SliceHeader, Val};
use crate::term::{FALSE, TermId, TermOp, Ty, int_range};
use crate::value::{CallMode, Choice, CreationContext};
use crate::{Assumption, CallAssumption, CallTarget, Origin, RawBind, RawId, RawSmt, VcError, at};

// Dispatch bodies are shared, but inline-depth accounting follows source call sites.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ActiveCall {
    Function(FuncId),
    Dispatch(FuncId, ir::StmtId),
}

impl<'a> Executor<'a> {
    /// Dispatches `copy`, `math/bits` intrinsics, abstract/cutoff boundaries, or inlined function calls.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn exec_call(
        &mut self,
        func: &Func,
        frame: &mut Frame,
        dsts: &[ValueId],
        callee: &'a Callee,
        args: &[Operand],
        origin: &'a ir::Origin,
        active: TermId,
    ) -> Result<(), VcError> {
        if callee.kind == CalleeKind::Builtin && callee.name == "make" {
            let [result] = dsts else {
                return invalid_ir!("make arity");
            };
            if args.is_empty() || args.len() > 2 {
                return invalid_ir!("make arity");
            }
            let len_term = self.eval_scalar(frame, &args[0])?;
            let len = self.terms.slice_bound(len_term)?;
            if args.len() == 2 {
                let cap_term = self.eval_scalar(frame, &args[1])?;
                let cap = self.terms.slice_bound(cap_term)?;
                if cap < len {
                    return self.set_value(
                        frame,
                        *result,
                        Val::Slice(crate::state::SliceHeader {
                            backing: Vec::new(),
                            window: crate::term::SliceWindow::Nil,
                        }),
                    );
                }
            }
            let slice_ty_id = func.value_ty(*result)?;
            let Type::Slice { elem } = self.program.underlying(slice_ty_id)? else {
                return invalid_ir!("make requires slice result");
            };
            let elem_term_ty = self.program.term_ty(*elem)?;
            let Val::Scalar(zero) = self.zero_val(*elem)? else {
                return unsupported!("non-scalar make element");
            };
            let arr_ty = Ty::Array {
                index: Box::new(Ty::MathInt),
                elem: Box::new(elem_term_ty),
            };
            let arr = self.terms.intern(TermOp::ConstArray, arr_ty, [zero]);
            let obj_idx = self.storage.alloc(slice_ty_id, Val::Array(arr));
            let slice = crate::state::SliceHeader {
                backing: vec![(obj_idx, crate::term::TRUE)],
                window: crate::term::SliceWindow::Elements { offset: 0, len },
            };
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
            let count = self.copy_arrays(&dst, &src, active)?;
            let ty = self.program.term_ty(func.value_ty(*result)?)?;
            let n = self.terms.intern(TermOp::Int(count.into()), ty, []);
            return self.set_value(frame, *result, Val::Scalar(n));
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

        let mut exceeded_limit = 0;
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
                .ok_or_else(|| VcError::InvalidIr("missing interface method".into()))?;
            let method = methods
                .iter()
                .find(|m| m.index == index)
                .ok_or_else(|| VcError::InvalidIr("unknown interface method".into()))?;
            if args.len() != method.params.len() + 1 || dsts.len() != method.results.len() {
                return invalid_ir!("interface method arity");
            }
            exceeded_limit = *limit;
        }

        let boundary = match callee.kind {
            CalleeKind::Iface if callee.func.0 == 0 => Some((
                CallMode::Summary { exceeded_limit },
                callee.name.as_str(),
                callee.contract,
            )),
            CalleeKind::Extern => Some((CallMode::Extern, callee.name.as_str(), callee.contract)),
            CalleeKind::Func => {
                let target = self.program.func(callee.func)?;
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
        if let Some((mode, name, contract)) = boundary {
            return self.abstract_call(
                frame,
                args,
                dsts,
                (mode, name, callee.func, contract),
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
        let (results, panicked) = self.run_func(
            callee.func,
            arg_vals,
            active,
            (callee.kind == CalleeKind::Iface).then_some((frame.func, origin)),
        )?;
        frame.panicked = self.terms.or(frame.panicked, panicked);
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
            let arr = self.storage.backing_array(i)?;
            snapshot = Some(snapshot.map_or(arr, |other| self.terms.ite(c, arr, other)));
        }
        if let Some(src) = snapshot {
            let mut elements = Vec::with_capacity(n as usize);
            for j in 0..n {
                let (x, y) = (self.terms.math_int(from + j), self.terms.math_int(to + j));
                elements.push((y, self.terms.select(src, x)?));
            }
            for &(i, c) in &dst.backing {
                let old = self.storage.backing_array(i)?;
                let mut arr = old;
                for &(index, value) in &elements {
                    arr = self.terms.store(arr, index, value)?;
                }
                let guard = self.terms.and(c, active);
                *self.storage.value_mut(i)? = Val::Array(self.terms.ite(guard, arr, old));
            }
        }
        Ok(n)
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
        (mode, name, target, contract): (CallMode, &'a str, FuncId, Option<ContractId>),
        origin: &'a ir::Origin,
        active: TermId,
    ) -> Result<(), VcError> {
        let site = frame.to_origin(origin);
        let loc = site.location(&self.program.files);
        let kind = mode.name();
        let suffix = format!(" at {loc}");
        let inputs = if mode == CallMode::Function && active != FALSE {
            let mut inputs = Vec::new();
            for arg in args {
                let ty = self.operand_type(frame, arg)?;
                let val = self.eval_operand(frame, arg)?;
                self.struct_leaves(ty, &val, &mut inputs, Some(&mut Vec::new()))
                    .map_err(|e| VcError::Unsupported(format!("{loc}: {kind} {name}: {e}")))?;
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
            let value = exec.choose_val(id, choice, &creation)?;
            exec.record_value(
                crate::WitnessScope::Reachable,
                &format!("{kind} {name} result{index}"),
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
        let limit = match mode {
            CallMode::Summary { exceeded_limit } if exceeded_limit > 0 => Some(exceeded_limit),
            _ => None,
        };
        self.record_call_assumption(&loc, kind, (name, contract), None, limit, &site);
        if let Some(id) = contract
            && let Some(predicates) = self.spec.contracts.get(&id)
        {
            let mut names = Vec::new();
            let mut terms = Vec::new();
            let symbols: HashSet<_> = predicates.iter().flat_map(|p| p.symbols.iter()).collect();
            let mut bind = |role, sym: String, operand: &Operand| -> Result<(), VcError> {
                if symbols.contains(&sym) {
                    terms.push(self.binding(frame, operand, &sym)?);
                    names.push((role, sym));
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
                let raw = RawId(self.raws.len() as u32);
                self.raws.push(RawSmt {
                    text: p.text.clone(),
                    binds: names
                        .iter()
                        .map(|(role, sym)| RawBind {
                            ty: None,
                            name: sym.clone(),
                            role: *role,
                            referenced: p.symbols.contains(sym),
                        })
                        .collect(),
                    origin: site.clone(),
                });
                let term = self.terms.intern(TermOp::Raw(raw), Ty::Bool, terms.clone());
                self.applied_contracts.entry(id).or_default().extend(
                    names.iter().zip(&terms).filter_map(|((role, sym), &res)| {
                        (*role == BindRole::Result && p.symbols.contains(sym))
                            .then_some((res, term))
                    }),
                );
                let term = self.terms.implies(active, term);
                self.assumptions.push(Assumption {
                    term,
                    origin: site.clone(),
                });
                self.record_call_assumption(
                    &loc,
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

    fn record_call_assumption(
        &mut self,
        loc: &str,
        kind: &'static str,
        (name, contract): (&'a str, Option<ContractId>),
        predicate: Option<&'a str>,
        implementor_limit: Option<usize>,
        site: &Origin,
    ) {
        if self
            .seen_assumptions
            .insert((loc.to_owned(), kind, name, predicate))
        {
            self.call_assumptions.push(CallAssumption {
                kind,
                target: match contract {
                    Some(id) => CallTarget::Contract(id),
                    None => CallTarget::Named(name.into()),
                },
                origin: site.clone(),
                predicate: predicate.map(String::from),
                implementor_limit,
            });
        }
    }

    /// Encodes `math/bits` 32/64-bit intrinsics and their safety traps over `MathInt`.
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
        let modulus = self.terms.math_int(modulus);
        let zero = self.terms.intern(TermOp::Int(0.into()), word.clone(), []);
        let one = self.terms.intern(TermOp::Int(1.into()), word.clone(), []);
        match (name, args) {
            ("bits.Add64" | "bits.Sub64", &[x, y, c]) => {
                let invalid = self.terms.intern(TermOp::Lt, Ty::Bool, [one, c]);
                self.trap(frame, origin, active, TrapKind::BitsCarry, invalid);
                let add = name == "bits.Add64";
                let op = if add { TermOp::Add } else { TermOp::Sub };
                let xy = self.terms.intern(op.clone(), Ty::MathInt, [x, y]);
                let raw = self.terms.intern(op, Ty::MathInt, [xy, c]);
                let (flag, fixed) = if add {
                    (
                        self.terms.intern(TermOp::Le, Ty::Bool, [modulus, raw]),
                        self.terms.intern(TermOp::Sub, Ty::MathInt, [raw, modulus]),
                    )
                } else {
                    (
                        self.terms.intern(TermOp::Lt, Ty::Bool, [raw, zero]),
                        self.terms.intern(TermOp::Add, Ty::MathInt, [raw, modulus]),
                    )
                };
                Ok(vec![
                    self.terms.intern(TermOp::Ite, word, [flag, fixed, raw]),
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
                let div_zero = self.terms.intern(TermOp::Eq, Ty::Bool, [d, zero]);
                let high_ge_d = self.terms.intern(TermOp::Le, Ty::Bool, [d, hi]);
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
            ("bits.Len64" | "bits.LeadingZeros64", &[x]) => {
                let int = Ty::Int {
                    bits: 64,
                    signed: true,
                };
                let width = self.terms.intern(TermOp::Int(64.into()), int.clone(), []);
                let mut len = width;
                for k in (0..64).rev() {
                    let threshold = self.terms.math_int(BigInt::from(1u8) << k);
                    let below = self.terms.intern(TermOp::Lt, Ty::Bool, [x, threshold]);
                    let val = self.terms.intern(TermOp::Int(k.into()), int.clone(), []);
                    len = self.terms.ite(below, val, len);
                }
                if name == "bits.LeadingZeros64" {
                    len = self.terms.intern(TermOp::Sub, int, [width, len]);
                }
                Ok(vec![len])
            }
            _ => invalid_ir!("unknown intrinsic or arity {name}"),
        }
    }
}
