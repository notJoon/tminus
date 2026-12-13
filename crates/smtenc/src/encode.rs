//! Encoding of verification conditions into SMT-LIB2 text.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use vcgen::ir::BindRole;

use indexmap::IndexSet;
use num_bigint::{BigInt, Sign};
use vcgen::term::{self, Term, TermId, TermOp, Ty};
use vcgen::{AssumptionId, ObligationId, ObligationKind, RawId, VerificationConditions};

use crate::{EncodeError, Encoder, EncoderConfig, Repr, SmtQuery};

/// Encodes `vc` into an SMT-LIB2 query under logic `ALL`.
pub fn encode(vc: &VerificationConditions, config: EncoderConfig) -> Result<SmtQuery, EncodeError> {
    let mut uses = HashMap::<TermId, usize>::new();
    for term in &vc.terms {
        for &arg in &term.args {
            *uses.entry(arg).or_default() += 1;
        }
    }
    let mut contracts = HashMap::<_, Vec<_>>::new();
    for &(result, predicate) in vc.applied_contracts.values().flatten() {
        contracts.entry(result).or_default().push(predicate);
    }
    let mut state = EncodeState {
        occupied: occupied_names(vc),
        uses,
        sorts: BTreeSet::new(),
        literals: Vec::new(),
        vc,
        enc: Encoder {
            config,
            bounds: HashMap::new(),
            memo: HashMap::new(),
            decls: Vec::new(),
        },
        functions: HashMap::new(),
        contracts,
        raw_bindings: BTreeMap::new(),
        binding_defs: Vec::new(),
    };

    let assumptions = vc
        .assumptions
        .iter()
        .map(|a| state.encode_term(a.term))
        .collect::<Result<Vec<_>, _>>()?;

    let mut ob_exprs = Vec::with_capacity(vc.obligations.len());
    for (idx, ob) in vc.obligations.iter().enumerate() {
        // Unchecked queries skip traps and keep model bounds and postconditions.
        if !config.check_safety && matches!(ob.kind, ObligationKind::Trap(_)) {
            continue;
        }
        let pred = state.encode_term(ob.predicate)?;
        let expr = if matches!(state.term_at(ob.guard)?.op, TermOp::Bool(true)) {
            pred
        } else {
            let guard = state.encode_term(ob.guard)?;
            format!("(=> {guard} {pred})")
        };
        ob_exprs.push((ObligationId(idx as u32), expr));
    }

    let mut probes = IndexSet::new();
    let mut work = WitnessWork::default();
    for (name, &(term, role)) in &state.raw_bindings {
        if matches!(role, BindRole::Pre | BindRole::PreObserve)
            && !matches!(
                state.term_at(term)?.op,
                TermOp::Int(_) | TermOp::Bool(_) | TermOp::StringLiteral(_)
            )
        {
            work.pre_names.entry(term).or_default().push(name.clone());
        }
    }
    let mut counts = HashMap::new();
    for (i, value) in vc.model_values.iter().enumerate() {
        let count = counts.entry(&value.name).or_insert(0);
        *count += 1;
        let name = if *count == 1 {
            value.name.clone()
        } else {
            format!("{} (call {})", value.name, count)
        };
        work.model_names.push(name);
        work.model_indices.entry(value.term).or_default().push(i);
    }
    let mut witnesses = Vec::new();
    for (id, expr) in ob_exprs {
        witnesses.push(state.witness(id, &expr, &mut probes, &mut work)?);
    }

    // Declarations come first because term encoding appends declare-consts and
    // define-funs while the asserts above are built.
    let mut body = String::new();
    for sort in &state.sorts {
        writeln!(body, "(declare-sort {sort} 0)").unwrap();
    }
    for decl in state
        .enc
        .decls
        .iter()
        .chain(&vc.smt_defs)
        .chain(&state.binding_defs)
    {
        writeln!(body, "{decl}").unwrap();
    }
    if state.literals.len() > 1 {
        writeln!(body, "(assert (distinct {}))", state.literals.join(" ")).unwrap();
    }
    for expr in &assumptions {
        writeln!(body, "(assert {expr})").unwrap();
    }

    let probe_names: Vec<_> = (0..probes.len())
        .map(|i| state.fresh_name(format!("$witness.{i}")))
        .collect();
    for ((expr, sort), name) in probes.into_iter().zip(&probe_names) {
        writeln!(
            body,
            "(declare-const {name} {sort})\n(assert (= {name} {expr}))"
        )
        .unwrap();
    }
    let holds = witnesses
        .iter()
        .map(|w| probe_names[w.holds].clone())
        .collect();
    let goal = format!("(assert (not {}))\n", nary("and", "true", holds));

    Ok(SmtQuery {
        spec: vc.spec.clone(),
        logic: "ALL".into(),
        body,
        goal,
        probes: probe_names,
        witnesses,
        assumptions: (0..vc.assumptions.len())
            .map(|i| AssumptionId(i as u32))
            .collect(),
        raws: (0..vc.raws.len()).map(|i| RawId(i as u32)).collect(),
        config,
    })
}

fn occupied_names(vc: &VerificationConditions) -> HashSet<String> {
    let mut names = HashSet::new();
    let mut reserve = |text: &str| {
        for token in
            text.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '$' | '_' | '.')))
        {
            if token.starts_with("$term_")
                || token.starts_with("$lit_")
                || token.starts_with("$witness.")
            {
                names.insert(token.to_owned());
            }
        }
    };
    for text in &vc.smt_defs {
        reserve(text);
    }
    for raw in &vc.raws {
        reserve(&raw.text);
        for bind in &raw.binds {
            reserve(&bind.name);
        }
    }
    for term in &vc.terms {
        if let TermOp::Var(name) | TermOp::Apply(name) = &term.op {
            reserve(name);
        }
    }
    names
}

#[derive(Default)]
struct WitnessWork {
    visited: HashSet<TermId>,
    pending: Vec<TermId>,
    pre_names: HashMap<TermId, Vec<String>>,
    model_indices: HashMap<TermId, Vec<usize>>,
    model_names: Vec<String>,
}

struct EncodeState<'a> {
    vc: &'a VerificationConditions,
    occupied: HashSet<String>,
    enc: Encoder,
    sorts: BTreeSet<String>,
    literals: Vec<String>,
    uses: HashMap<TermId, usize>,
    functions: HashMap<String, (Vec<String>, String)>,
    contracts: HashMap<TermId, Vec<TermId>>,
    raw_bindings: BTreeMap<String, (TermId, BindRole)>,
    binding_defs: Vec<String>,
}

impl<'a> EncodeState<'a> {
    fn fresh_name(&mut self, base: String) -> String {
        if self.occupied.insert(base.clone()) {
            return base;
        }
        for i in 1.. {
            let candidate = format!("{base}.{i}");
            if self.occupied.insert(candidate.clone()) {
                return candidate;
            }
        }
        unreachable!()
    }

    fn witness(
        &mut self,
        id: ObligationId,
        expr: &str,
        probes: &mut IndexSet<(String, String)>,
        work: &mut WitnessWork,
    ) -> Result<crate::Witness, EncodeError> {
        let ob = &self.vc.obligations[id.0 as usize];
        let visited = &mut work.visited;
        visited.clear();
        let mut models = Vec::new();
        let mut names = BTreeSet::new();
        let pending = &mut work.pending;
        pending.extend([ob.guard, ob.predicate]);
        while let Some(term) = pending.pop() {
            if !visited.insert(term) {
                continue;
            }
            if let Some(pre) = work.pre_names.get(&term) {
                names.extend(pre.iter().cloned())
            }
            if let Some(indices) = work.model_indices.get(&term) {
                models.extend_from_slice(indices)
            }
            if let Some(contracts) = self.contracts.get(&term) {
                pending.extend(contracts);
            }
            let node = self.term_at(term)?;
            if let TermOp::Raw(raw) = node.op {
                let id = raw.0 as usize;
                let raw = &self.vc.raws[id];
                for (bind, &arg) in raw.binds.iter().zip(&node.args) {
                    if bind.referenced {
                        pending.push(arg);
                        if !matches!(
                            bind.role,
                            BindRole::Argument | BindRole::Result | BindRole::Literal
                        ) {
                            names.insert(bind.name.clone());
                        }
                    }
                }
            } else {
                pending.extend(&node.args);
            }
        }
        let mut values = Vec::new();
        for name in names {
            if let Some(&(term, _)) = self.raw_bindings.get(&name) {
                values.push(crate::WitnessValue {
                    name,
                    probe: probes
                        .insert_full((
                            self.enc.memo[&(term, Repr::Natural)].clone(),
                            smt_sort(&self.term_at(term)?.ty)?,
                        ))
                        .0,
                    guard: None,
                });
            }
        }
        models.sort_unstable();
        for i in models {
            let value = &self.vc.model_values[i];
            values.push(crate::WitnessValue {
                name: work.model_names[i].clone(),
                probe: probes
                    .insert_full((
                        self.encode_term(value.term)?,
                        smt_sort(&self.term_at(value.term)?.ty)?,
                    ))
                    .0,
                guard: Some(
                    probes
                        .insert_full((self.encode_term(value.active)?, "Bool".into()))
                        .0,
                ),
            });
        }
        Ok(crate::Witness {
            obligation: id,
            holds: probes.insert_full((expr.to_owned(), "Bool".into())).0,
            values,
        })
    }

    fn term_at(&self, id: TermId) -> Result<&'a Term, EncodeError> {
        self.vc
            .terms
            .get_index(id.0 as usize)
            .ok_or_else(|| EncodeError::InvalidVc(format!("TermId {} out of range", id.0)))
    }

    fn encode_term(&mut self, id: TermId) -> Result<String, EncodeError> {
        // Unrolled loops can produce dependency chains deeper than the native stack.
        let mut pending = vec![(id, false)];
        while let Some((next, ready)) = pending.pop() {
            if self.enc.memo.contains_key(&(next, Repr::Natural)) {
                continue;
            }
            if ready {
                self.encode_node(next)?;
            } else {
                let term = self.term_at(next)?;
                pending.push((next, true));
                for &arg in term.args.iter().rev() {
                    if arg.0 >= next.0 {
                        return Err(EncodeError::InvalidVc(
                            "term dependency is not earlier than its use".into(),
                        ));
                    }
                    pending.push((arg, false));
                }
            }
        }
        Ok(self.enc.memo[&(id, Repr::Natural)].clone())
    }

    fn encode_node(&mut self, id: TermId) -> Result<(), EncodeError> {
        let term = self.term_at(id)?;
        let expr = match &term.op {
            TermOp::StringLiteral(_) => {
                let name = self.fresh_name(format!("$lit_{}", id.0));
                self.encode_var(&name, &term.ty)?;
                self.literals.push(name.clone());
                name
            }
            TermOp::Int(n) => encode_int_literal(n, &term.ty)?,
            TermOp::Bool(b) => b.to_string(),
            TermOp::Var(name) => self.encode_var(name, &term.ty)?,

            TermOp::Not => {
                let [a] = self.encode_fixed::<1>(&term.args)?;
                format!("(not {a})")
            }
            TermOp::And => nary("and", "true", self.encode_many(&term.args)?),
            TermOp::Or => nary("or", "false", self.encode_many(&term.args)?),
            TermOp::Ite => {
                let [c, t, e] = self.encode_fixed::<3>(&term.args)?;
                format!("(ite {c} {t} {e})")
            }
            TermOp::Implies | TermOp::Eq | TermOp::Lt | TermOp::Le => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                if matches!(term.op, TermOp::Lt | TermOp::Le) {
                    for arg in &term.args {
                        let ty = &self.term_at(*arg)?.ty;
                        if !matches!(ty, Ty::MathInt | Ty::Int { .. }) {
                            return Err(EncodeError::InvalidVc(format!(
                                "term {}: {:?} requires integer operands, operand {} has type {ty:?}",
                                id.0, term.op, arg.0
                            )));
                        }
                    }
                }
                format!("({} {a} {b})", smt_symbol(&term.op))
            }

            // Arithmetic wraps once at the result type, whatever the op.
            TermOp::Add | TermOp::Sub | TermOp::Mul | TermOp::Neg => {
                let args = self.encode_many(&term.args)?;
                let want = if term.op == TermOp::Neg { 1 } else { 2 };
                if args.len() != want {
                    return Err(arity_error(want, args.len()));
                }
                let expr = format!("({} {})", smt_symbol(&term.op), args.join(" "));
                wrap_for_type(expr, &term.ty)?
            }

            // Go integer division truncates toward zero before wrapping at the type width.
            TermOp::Quo => {
                let [a, b] = self.encode_fixed::<2>(&term.args)?;
                let trunc = match &term.ty {
                    Ty::Int { signed: false, .. } => format!("(div {a} {b})"),
                    _ => format!(
                        "(let ((a {a}) (b {b})) (ite (= (< a 0) (< b 0)) (div (abs a) (abs b)) (- (div (abs a) (abs b)))))"
                    ),
                };
                wrap_for_type(trunc, &term.ty)?
            }

            TermOp::ConstArray => {
                let [v] = self.encode_fixed(&term.args)?;
                format!("((as const {}) {v})", smt_sort(&term.ty)?)
            }
            TermOp::Select => {
                let [a, i] = self.encode_fixed(&term.args)?;
                format!("(select {a} {i})")
            }
            TermOp::Store => {
                let [a, i, v] = self.encode_fixed(&term.args)?;
                format!("(store {a} {i} {v})")
            }
            TermOp::Convert => {
                let [a] = self.encode_fixed(&term.args)?;
                wrap_for_type(a, &term.ty)?
            }
            TermOp::Rem => {
                let [a, b] = self.encode_fixed(&term.args)?;
                if matches!(term.ty, Ty::Int { signed: true, .. }) {
                    format!(
                        "(let ((a {a}) (b {b})) (let ((r (mod (abs a) (abs b)))) (ite (< a 0) (- r) r)))"
                    )
                } else {
                    format!("(mod {a} {b})")
                }
            }
            TermOp::BitOr if let Some(expr) = self.shifted_digit_or(term)? => expr,
            TermOp::BitAnd if let Some(expr) = self.constant_mask(term)? => expr,
            TermOp::Shl | TermOp::Shr if let Some(expr) = self.constant_shift(term)? => expr,
            TermOp::BitAnd
            | TermOp::BitOr
            | TermOp::BitXor
            | TermOp::BitAndNot
            | TermOp::Shr
            | TermOp::Shl => {
                let [a, b] = self.encode_fixed(&term.args)?;
                let Ty::Int { bits, signed } = term.ty else {
                    return Err(EncodeError::InvalidVc(
                        "bit operation requires integer".into(),
                    ));
                };
                word_bit_op(&term.op, &a, &b, bits, signed)?
            }
            TermOp::BitNot => {
                let [v] = self.encode_fixed(&term.args)?;
                let Ty::Int { bits, signed } = term.ty else {
                    return Err(EncodeError::InvalidVc("complement requires integer".into()));
                };
                let mask = if signed {
                    BigInt::from(-1)
                } else {
                    int_range(bits)?.0 - 1u8
                };
                format!("(- {} {v})", format_bigint(&mask))
            }
            TermOp::Apply(name) => {
                if !is_valid_smt_ident(name) {
                    return Err(EncodeError::InvalidBindingName(name.clone()));
                }

                let mut domain = Vec::new();
                for &a in &term.args {
                    let ty = &self.term_at(a)?.ty;
                    collect_sorts(ty, &mut self.sorts);
                    domain.push(smt_sort(ty)?);
                }
                collect_sorts(&term.ty, &mut self.sorts);
                let range = smt_sort(&term.ty)?;
                let signature = (domain, range);
                if let Some(previous) = self.functions.get(name) {
                    if previous != &signature {
                        return Err(EncodeError::InvalidVc(format!(
                            "term {}: conflicting signature for {name}: {previous:?} and {signature:?}",
                            id.0
                        )));
                    }
                } else {
                    self.enc.decls.push(format!(
                        "(declare-fun {name} ({}) {})",
                        signature.0.join(" "),
                        signature.1
                    ));
                    self.functions.insert(name.clone(), signature);
                }
                let args = self.encode_many(&term.args)?;
                if args.is_empty() {
                    name.clone()
                } else {
                    format!("({name} {})", args.join(" "))
                }
            }
            TermOp::Raw(raw_id) => self.encode_raw(*raw_id, &term.args)?,
        };

        let expr = if !term.args.is_empty()
            && !matches!(term.op, TermOp::Raw(_))
            && self.uses.get(&id).copied().unwrap_or(0) > 1
        {
            let name = self.fresh_name(format!("$term_{}", id.0));
            let sort = smt_sort(&term.ty)?;
            self.binding_defs
                .push(format!("(define-fun {name} () {sort} {expr})"));
            name
        } else {
            expr
        };
        self.enc.memo.insert((id, Repr::Natural), expr);
        Ok(())
    }

    fn shifted_digit_or(&mut self, term: &Term) -> Result<Option<String>, EncodeError> {
        let ([a, b], &Ty::Int { bits, signed }) = (term.args.as_slice(), &term.ty) else {
            return Ok(None);
        };
        for (hi, lo) in [(*a, *b), (*b, *a)] {
            let shift = self.term_at(hi)?;
            let low = self.term_at(lo)?;
            if shift.op != TermOp::Shl || shift.ty != term.ty || low.ty != term.ty {
                continue;
            }
            let [_, k] = shift.args.as_slice() else {
                continue;
            };
            let Some(k) = shift_count(self.term_at(*k)?, bits).filter(|k| (1..bits).contains(k))
            else {
                continue;
            };
            if !signed
                && low.op == TermOp::Shr
                && let [_, r] = low.args.as_slice()
                && shift_count(self.term_at(*r)?, bits).is_some_and(|r| r >= bits - k)
            {
                // The logical right shift occupies at most the k bits cleared by the left shift.
                let hi = self.encode_term(hi)?;
                let lo = self.encode_term(lo)?;
                return Ok(Some(format!("(+ {hi} {lo})")));
            }
            let (TermOp::Sub, [x, base]) = (&low.op, low.args.as_slice()) else {
                continue;
            };
            let Some(base) = integer_literal(self.term_at(*base)?) else {
                continue;
            };
            let limit = format_bigint(&(&base + (BigInt::from(1u8) << k)));
            let base = format_bigint(&base);
            let x = self.encode_term(*x)?;
            let hi = self.encode_term(hi)?;
            let fallback = word_bit_op(&TermOp::BitOr, "hi", "lo", bits, signed)?;
            // In this interval x-base fits in the k zero low bits of the shifted word.
            return Ok(Some(format!(
                "(let ((hi {hi}) (x {x})) (let ((lo (- x {base}))) (ite (and (<= {base} x) (< x {limit})) (+ hi lo) {fallback})))"
            )));
        }
        Ok(None)
    }

    fn constant_mask(&mut self, term: &Term) -> Result<Option<String>, EncodeError> {
        let ([lhs, rhs], &Ty::Int { bits, signed }) = (term.args.as_slice(), &term.ty) else {
            return Ok(None);
        };
        let (modulus, half) = int_range(bits)?;
        for (mask, value) in [(rhs, lhs), (lhs, rhs)] {
            let Some(literal) = integer_literal(self.term_at(*mask)?) else {
                continue;
            };
            let mask = wrap_literal(&literal, false, &modulus, &half);
            let period = &mask + 1u8;
            if (&mask & &period) != BigInt::ZERO {
                continue;
            }
            let value = self.encode_term(*value)?;
            return Ok(Some(if signed && period == modulus {
                wrap_int(&value, bits, true)?
            } else {
                format!("(mod {value} {period})")
            }));
        }
        Ok(None)
    }

    /// Project the high bit through same-width bitwise operators. Shared subtrees
    /// use their existing word binding so a DAG never expands into a tree.
    fn high_bit(&mut self, root: TermId, bits: u16) -> Result<Option<String>, EncodeError> {
        let (modulus, half) = int_range(bits)?;
        let mut expr = String::new();
        let mut pending = vec![Some(root)];
        while let Some(item) = pending.pop() {
            let Some(id) = item else {
                expr.push(')');
                continue;
            };
            let term = self.term_at(id)?;
            let op = match (&term.op, term.args.len()) {
                (TermOp::BitAnd, 2) => Some("and"),
                (TermOp::BitOr, 2) => Some("or"),
                (TermOp::BitXor, 2) => Some("xor"),
                (TermOp::BitAndNot, 2) => Some("=>"),
                (TermOp::BitNot, 1) => Some("not"),
                _ => None,
            };
            if id != root {
                expr.push(' ');
            }
            if let Some(op) = op
                && matches!(term.ty, Ty::Int { bits: width, .. } if width == bits)
                && (id == root || self.uses.get(&id).copied().unwrap_or(0) <= 1)
            {
                if term.op == TermOp::BitAndNot {
                    // At one bit, a &^ b is the negation of (a => b).
                    expr.push_str("(not ");
                    pending.push(None);
                }
                write!(expr, "({op}").unwrap();
                pending.push(None);
                pending.extend(term.args.iter().rev().copied().map(Some));
            } else if id == root {
                return Ok(None);
            } else {
                let word = self.encode_term(id)?;
                write!(expr, "(>= (mod {word} {modulus}) {half})").unwrap();
            }
        }
        Ok(Some(expr))
    }

    fn constant_shift(&mut self, term: &Term) -> Result<Option<String>, EncodeError> {
        let ([lhs, rhs], &Ty::Int { bits, signed }) = (term.args.as_slice(), &term.ty) else {
            return Ok(None);
        };
        let Some(shift) = shift_count(self.term_at(*rhs)?, bits) else {
            return Ok(None);
        };
        if term.op == TermOp::Shr
            && bits > 1
            && shift == bits - 1
            && let Some(high) = self.high_bit(*lhs, bits)?
        {
            let set = if signed { "(- 1)" } else { "1" };
            return Ok(Some(format!("(ite {high} {set} 0)")));
        }
        let value = self.encode_term(*lhs)?;
        let expr = if shift == 0 {
            wrap_int(&value, bits, signed)?
        } else if shift == bits && (term.op == TermOp::Shl || !signed) {
            format!("(mod {value} 1)")
        } else {
            let factor = BigInt::from(1u8) << shift;
            if term.op == TermOp::Shl {
                wrap_int(&format!("(* {value} {factor})"), bits, signed)?
            } else {
                // SMT div rounds down, including for a negative signed word.
                let word = wrap_int(&value, bits, signed)?;
                format!("(div {word} {factor})")
            }
        };
        Ok(Some(expr))
    }

    fn encode_var(&mut self, name: &str, ty: &Ty) -> Result<String, EncodeError> {
        if !is_valid_smt_ident(name) {
            return Err(EncodeError::InvalidBindingName(name.to_owned()));
        }
        // The term memo encodes each Var once, so it is declared once.
        collect_sorts(ty, &mut self.sorts);
        let sort = smt_sort(ty)?;
        self.enc
            .decls
            .push(format!("(declare-const {name} {sort})"));
        Ok(name.to_owned())
    }

    fn encode_many(&mut self, args: &[TermId]) -> Result<Vec<String>, EncodeError> {
        args.iter().map(|&a| self.encode_term(a)).collect()
    }

    fn encode_fixed<const N: usize>(
        &mut self,
        args: &[TermId],
    ) -> Result<[String; N], EncodeError> {
        if args.len() != N {
            return Err(arity_error(N, args.len()));
        }
        Ok(self
            .encode_many(args)?
            .try_into()
            .expect("length checked above"))
    }

    fn encode_raw(&mut self, raw_id: RawId, args: &[TermId]) -> Result<String, EncodeError> {
        let raw =
            self.vc.raws.get(raw_id.0 as usize).ok_or_else(|| {
                EncodeError::InvalidVc(format!("RawId {} out of range", raw_id.0))
            })?;
        if raw.binds.len() != args.len() {
            return Err(EncodeError::InvalidVc(format!(
                "raw bind count {} does not match arg count {}",
                raw.binds.len(),
                args.len()
            )));
        }

        let mut encoded_binds = Vec::with_capacity(args.len());
        for &arg_id in args {
            let sort = smt_sort(&self.term_at(arg_id)?.ty)?;
            let expr = self.encode_term(arg_id)?;
            encoded_binds.push((arg_id, sort, expr));
        }

        let mut locals = String::new();
        for (bind, (arg_id, sort, expr)) in raw.binds.iter().zip(encoded_binds) {
            let name = &bind.name;
            if !is_valid_smt_ident(name) {
                return Err(EncodeError::InvalidBindingName(name.clone()));
            }
            if matches!(bind.role, BindRole::Argument | BindRole::Result) {
                write!(locals, "({name} {expr})").unwrap();
                continue;
            }
            match self.raw_bindings.get(name) {
                Some(&(prev, role)) if prev == arg_id && role == bind.role => {}
                Some(_) => {
                    return Err(EncodeError::ConflictingBinding { name: name.clone() });
                }
                None => {
                    self.raw_bindings.insert(name.clone(), (arg_id, bind.role));
                    self.binding_defs
                        .push(format!("(define-fun {name} () {sort} {expr})"));
                }
            }
        }
        if locals.is_empty() {
            Ok(raw.text.clone())
        } else {
            Ok(format!("(let ({locals}) {})", raw.text))
        }
    }
}

fn arity_error(want: usize, got: usize) -> EncodeError {
    EncodeError::InvalidVc(format!("expected {want} term arguments, got {got}"))
}

/// Folds `args` under an associative `op` whose identity is `unit`.
fn nary(op: &str, unit: &str, mut args: Vec<String>) -> String {
    match args.len() {
        0 => unit.to_owned(),
        1 => args.pop().unwrap(),
        _ => format!("({op} {})", args.join(" ")),
    }
}

fn smt_symbol(op: &TermOp) -> &'static str {
    match op {
        TermOp::Implies => "=>",
        TermOp::Eq => "=",
        TermOp::Lt => "<",
        TermOp::Le => "<=",
        TermOp::Add => "+",
        TermOp::Sub | TermOp::Neg => "-",
        TermOp::Mul => "*",
        other => unreachable!("no SMT symbol for {other:?}"),
    }
}

fn collect_sorts(ty: &Ty, sorts: &mut BTreeSet<String>) {
    match ty {
        Ty::Str => {
            sorts.insert("Str".into());
        }
        Ty::Sort(name) => {
            sorts.insert(name.clone());
        }
        Ty::Array { index, elem } => {
            collect_sorts(index, sorts);
            collect_sorts(elem, sorts);
        }
        _ => (),
    }
}

fn smt_sort(ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::Sort(name) if is_valid_smt_ident(name) => Ok(name.clone()),
        Ty::Str => Ok("Str".into()),
        Ty::Bool => Ok("Bool".into()),
        Ty::Int { .. } | Ty::MathInt => Ok("Int".into()),
        Ty::Array { index, elem } => {
            Ok(format!("(Array {} {})", smt_sort(index)?, smt_sort(elem)?))
        }
        other => Err(EncodeError::Unsupported(format!("SMT sort for {other:?}"))),
    }
}

fn format_bigint(n: &BigInt) -> String {
    if n.sign() == Sign::Minus {
        format!("(- {})", n.magnitude())
    } else {
        n.to_string()
    }
}

/// Returns 2^bits and 2^(bits-1), the modulus and half range of a `bits` wide integer.
fn int_range(bits: u16) -> Result<(BigInt, BigInt), EncodeError> {
    term::int_range(bits).ok_or_else(|| EncodeError::InvalidVc("zero-width integer type".into()))
}

/// The Int value of a literal after its own type's conversion.
fn integer_literal(term: &Term) -> Option<BigInt> {
    let TermOp::Int(n) = &term.op else {
        return None;
    };
    match term.ty {
        Ty::MathInt => Some(n.clone()),
        Ty::Int { bits, signed } => {
            let (modulus, half) = term::int_range(bits)?;
            Some(wrap_literal(n, signed, &modulus, &half))
        }
        _ => None,
    }
}

/// The value of `n` converted to the integer type with the given range.
fn wrap_literal(n: &BigInt, signed: bool, modulus: &BigInt, half: &BigInt) -> BigInt {
    let value = n & (modulus - 1u8);
    if signed && value >= *half {
        value - modulus
    } else {
        value
    }
}

/// A literal shift count clamped to `bits`, or None for a negative or non-literal count.
fn shift_count(term: &Term, bits: u16) -> Option<u16> {
    let count = integer_literal(term)?;
    (count.sign() != Sign::Minus).then(|| u16::try_from(&count).unwrap_or(u16::MAX).min(bits))
}

/// The bit-vector encoding of a word operation on two Int operands.
fn word_bit_op(
    op: &TermOp,
    a: &str,
    b: &str,
    bits: u16,
    signed: bool,
) -> Result<String, EncodeError> {
    let name = match op {
        TermOp::BitAnd | TermOp::BitAndNot => "bvand",
        TermOp::BitOr => "bvor",
        TermOp::BitXor => "bvxor",
        TermOp::Shl => "bvshl",
        _ if signed => "bvashr",
        _ => "bvlshr",
    };
    let count = if matches!(op, TermOp::Shl | TermOp::Shr) {
        format!("(ite (>= {b} {bits}) {bits} {b})")
    } else {
        b.to_owned()
    };
    let mut rhs = format!("((_ int2bv {bits}) {count})");
    if *op == TermOp::BitAndNot {
        rhs = format!("(bvnot {rhs})");
    }
    let natural = format!("(bv2nat ({name} ((_ int2bv {bits}) {a}) {rhs}))");
    if signed {
        wrap_int(&natural, bits, true)
    } else {
        Ok(natural)
    }
}

fn encode_int_literal(n: &BigInt, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(format_bigint(n)),
        Ty::Int { bits, signed } => {
            let (modulus, half) = int_range(*bits)?;
            Ok(format_bigint(&wrap_literal(n, *signed, &modulus, &half)))
        }
        other => Err(EncodeError::InvalidVc(format!(
            "int literal has non-int type {other:?}"
        ))),
    }
}

fn wrap_for_type(expr: String, ty: &Ty) -> Result<String, EncodeError> {
    match ty {
        Ty::MathInt => Ok(expr),
        Ty::Int { bits, signed } => wrap_int(&expr, *bits, *signed),
        other => Err(EncodeError::InvalidVc(format!(
            "arithmetic result has non-int type {other:?}"
        ))),
    }
}

fn wrap_int(expr: &str, bits: u16, signed: bool) -> Result<String, EncodeError> {
    let (modulus, half) = int_range(bits)?;
    if signed {
        Ok(format!("(- (mod (+ {expr} {half}) {modulus}) {half})"))
    } else {
        Ok(format!("(mod {expr} {modulus})"))
    }
}

fn is_valid_smt_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() || bytes[0].is_ascii_digit() {
        return false;
    }
    bytes.iter().copied().all(|b| {
        b.is_ascii_alphanumeric()
            || matches!(
                b,
                b'~' | b'!'
                    | b'@'
                    | b'$'
                    | b'%'
                    | b'^'
                    | b'&'
                    | b'*'
                    | b'_'
                    | b'-'
                    | b'+'
                    | b'='
                    | b'<'
                    | b'>'
                    | b'.'
                    | b'?'
                    | b'/'
            )
    })
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;
    use vcgen::ir::{FuncId, StmtId};
    use vcgen::term::{TermOp, TermTable, Ty, intern};
    use vcgen::{Obligation, ObligationKind, Origin, RawId, RawSmt, VerificationConditions};

    use super::*;

    const CFG: EncoderConfig = EncoderConfig {
        use_bounds: false,
        check_safety: true,
    };
    const I64: Ty = Ty::Int {
        bits: 64,
        signed: true,
    };

    fn dummy_origin() -> Origin {
        Origin {
            func: FuncId(0),
            stmt: StmtId(0),
            span: None,
            spec: None,
        }
    }

    fn int(terms: &mut TermTable, v: i64) -> TermId {
        intern(terms, TermOp::Int(BigInt::from(v)), I64, vec![])
    }

    fn post(guard: TermId, predicate: TermId) -> Obligation {
        Obligation {
            kind: ObligationKind::Postcondition,
            guard,
            predicate,
            origin: dummy_origin(),
        }
    }

    fn raw(text: &str, bind: &str) -> RawSmt {
        RawSmt {
            text: text.into(),
            binds: vec![vcgen::RawBind {
                name: bind.into(),
                role: BindRole::Post,
                referenced: true,
            }],
            origin: dummy_origin(),
        }
    }

    fn query(terms: TermTable, obligations: Vec<Obligation>) -> VerificationConditions {
        VerificationConditions {
            spec: "sorts".into(),
            terms,
            obligations,
            smt_defs: vec![],
            model_values: vec![],
            assumptions: vec![],
            raws: vec![],
            call_assumptions: vec![],
            applied_contracts: Default::default(),
        }
    }

    #[test]
    fn apply_rejects_conflicting_signatures() {
        for (args, result) in [
            (vec![], Ty::Bool),
            (vec![TermId(1)], Ty::Bool),
            (vec![TermId(0)], I64),
        ] {
            let mut terms = TermTable::new();
            let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            int(&mut terms, 1);
            let f = TermOp::Apply("f".into());
            let first = intern(&mut terms, f.clone(), Ty::Bool, vec![guard]);
            let second = intern(&mut terms, f, result, args);
            let eq = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![second, second]);
            let vc = query(terms, vec![post(guard, first), post(guard, eq)]);
            let reason = encode(&vc, CFG).unwrap_err().to_string();
            assert!(
                reason.contains("term 3") && reason.contains("conflicting signature for f"),
                "{reason}"
            );
        }
    }

    #[test]
    fn comparisons_require_ordered_operands() {
        for op in [TermOp::Lt, TermOp::Le] {
            for ty in [Ty::Str, Ty::Sort("Bytes32".into())] {
                let mut terms = TermTable::new();
                let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
                let n = int(&mut terms, 1);
                let other = intern(&mut terms, TermOp::Var("x".into()), ty, vec![]);
                let pred = intern(&mut terms, op.clone(), Ty::Bool, vec![n, other]);
                let reason = encode(&query(terms, vec![post(guard, pred)]), CFG)
                    .unwrap_err()
                    .to_string();
                assert!(
                    reason.contains("term 3") && reason.contains("requires integer operands"),
                    "{reason}"
                );
            }
        }
    }

    #[test]
    fn generated_names_avoid_raw_bindings() {
        let mut terms = TermTable::new();
        let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let lit = intern(
            &mut terms,
            TermOp::StringLiteral("61".into()),
            Ty::Str,
            vec![],
        );
        let eq = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![lit, lit]);
        let r = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![eq, eq]);
        let mut vc = query(terms, vec![post(guard, r)]);
        let mut predicate = raw("(and $lit_1 $term_2)", "$lit_1");
        predicate.binds.push(vcgen::RawBind {
            name: "$term_2".into(),
            role: BindRole::Post,
            referenced: true,
        });
        vc.raws.push(predicate);
        let body = encode(&vc, CFG).unwrap().body;
        assert!(!body.contains("(declare-const $lit_1 Str)"), "{body}");
        assert_eq!(body.matches("(define-fun $term_2 ").count(), 1, "{body}");
    }

    #[test]
    fn model_binding_visibility_uses_roles() {
        let mut terms = TermTable::new();
        let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let snapshot = intern(&mut terms, TermOp::Var("snapshot".into()), Ty::Str, vec![]);
        let literal = intern(
            &mut terms,
            TermOp::StringLiteral("61".into()),
            Ty::Str,
            vec![],
        );
        let r = intern(
            &mut terms,
            TermOp::Raw(RawId(0)),
            Ty::Bool,
            vec![snapshot, literal],
        );
        let mut predicate = raw("(= $str_snapshot user_literal)", "$str_snapshot");
        predicate.binds[0].role = BindRole::Snapshot;
        predicate.binds.push(vcgen::RawBind {
            name: "user_literal".into(),
            role: BindRole::Literal,
            referenced: true,
        });
        let vc = VerificationConditions {
            applied_contracts: Default::default(),
            model_values: vec![],
            call_assumptions: vec![],
            spec: "roles".into(),
            smt_defs: vec![],
            terms,
            raws: vec![predicate],
            assumptions: vec![],
            obligations: vec![post(guard, r)],
        };
        let query = encode(&vc, CFG).unwrap();
        let values = &query.witnesses[0].values;
        assert_eq!(values.len(), 1);
        assert_eq!(values[0].name, "$str_snapshot");
    }

    #[test]
    fn conflicting_raw_bindings_in_same_harness_return_error() {
        let mut terms = TermTable::new();
        let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let t_one = int(&mut terms, 1);
        let t_two = int(&mut terms, 2);
        let r0 = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![t_one]);
        let r1 = intern(&mut terms, TermOp::Raw(RawId(1)), Ty::Bool, vec![t_two]);

        let vc = VerificationConditions {
            applied_contracts: Default::default(),
            model_values: vec![],
            call_assumptions: vec![],
            smt_defs: vec![],
            spec: "conflict".into(),
            terms,
            raws: vec![raw("(= post_r 1)", "post_r"), raw("(= post_r 2)", "post_r")],
            assumptions: vec![],
            obligations: vec![post(t_true, r0), post(t_true, r1)],
        };

        let err = encode(&vc, CFG).unwrap_err();
        assert_eq!(
            err,
            EncodeError::ConflictingBinding {
                name: "post_r".into()
            }
        );
    }

    #[test]
    fn signed_64_bit_arithmetic_wraps_and_quo_truncates_toward_zero() {
        for (op, lhs, rhs, expected) in [
            (TermOp::Sub, i64::MIN, 1, i64::MAX),
            (TermOp::Quo, -7, 2, -3),
            (TermOp::Quo, 7, -2, -3),
            (TermOp::Quo, -7, -2, 3),
            (TermOp::Quo, i64::MIN, -1, i64::MIN),
        ] {
            let mut terms = TermTable::new();
            let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            let a = int(&mut terms, lhs);
            let b = int(&mut terms, rhs);
            let res = intern(&mut terms, op.clone(), I64, vec![a, b]);
            let want = int(&mut terms, expected);
            let eq = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![res, want]);

            let vc = VerificationConditions {
                applied_contracts: Default::default(),
                model_values: vec![],
                call_assumptions: vec![],
                smt_defs: vec![],
                spec: format!("{op:?}_{lhs}_{rhs}"),
                terms,
                raws: vec![],
                assumptions: vec![],
                obligations: vec![post(t_true, eq)],
            };
            let query = encode(&vc, CFG).unwrap();
            assert_eq!(query.logic, "ALL");
            let solver = z3::Solver::new_for_logic("ALL").unwrap();
            solver
                .load_smtlib2(format!("(set-logic ALL)\n{}{}", query.body, query.goal))
                .unwrap();
            assert_eq!(
                solver.check(),
                z3::SatResult::Unsat,
                "failed {op:?}({lhs}, {rhs}) == {expected}"
            );
        }
    }

    #[test]
    fn zero_bit_results_preserve_operand_sort_checks() {
        let mut cfg = z3::Config::new();
        cfg.set_param_value("smtlib2_compliant", "true");
        z3::with_z3_config(&cfg, || {
            for (op, count) in [(TermOp::BitAnd, 0), (TermOp::Shl, 8), (TermOp::Shr, 9)] {
                let mut terms = TermTable::new();
                let bad = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
                let rhs = int(&mut terms, count);
                let ty = Ty::Int {
                    signed: false,
                    bits: 8,
                };
                let result = intern(&mut terms, op, ty, vec![bad, rhs]);
                let zero = int(&mut terms, 0);
                let equals = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![result, zero]);
                let query = encode(&query(terms, vec![post(bad, equals)]), CFG).unwrap();
                let solver = z3::Solver::new_for_logic("ALL").unwrap();
                assert!(
                    solver
                        .load_smtlib2(format!("(set-logic ALL)\n{}{}", query.body, query.goal))
                        .is_err()
                );
            }
        });
    }

    #[test]
    fn high_bit_shift_rejects_malformed_bit_not() {
        let mut terms = TermTable::new();
        let zero = int(&mut terms, 0);
        let x = intern(&mut terms, TermOp::BitNot, I64, vec![zero, zero]);
        let count = int(&mut terms, 63);
        let shift = intern(&mut terms, TermOp::Shr, I64, vec![x, count]);
        let vc = query(terms, vec![]);
        let mut state = EncodeState {
            vc: &vc,
            enc: Encoder {
                config: CFG,
                bounds: HashMap::new(),
                memo: HashMap::new(),
                decls: Vec::new(),
            },
            occupied: HashSet::new(),
            sorts: BTreeSet::new(),
            literals: Vec::new(),
            uses: HashMap::new(),
            functions: HashMap::new(),
            contracts: HashMap::new(),
            raw_bindings: BTreeMap::new(),
            binding_defs: Vec::new(),
        };
        // encode_term would reject x before the shift reaches high_bit.
        assert_eq!(state.encode_node(shift), Err(arity_error(1, 2)));
    }

    #[test]
    fn constant_bit_ops_match_fixed_width_words() {
        use TermOp::{BitAnd, Shl, Shr};
        let u8_ty = Ty::Int {
            bits: 8,
            signed: false,
        };
        // The variable has no range assumption: bit operations must narrow it on input.
        for (op, bits, signed, x, rhs, rhs_ty, want) in [
            (Shl, 8, false, 0x181i128, 1i128, Ty::MathInt, 2i128),
            (Shl, 8, true, 0x7f, 1, Ty::MathInt, -2),
            (Shl, 8, true, 0xff, 0, Ty::MathInt, -1),
            (Shl, 8, false, 1, 8, Ty::MathInt, 0),
            (Shl, 64, false, 1, 1 << 100, Ty::MathInt, 0),
            (Shr, 8, true, 0xfd, 1, Ty::MathInt, -2),
            (Shr, 8, true, -129, 7, Ty::MathInt, 0),
            (Shr, 8, true, 0x80, 1 << 100, Ty::MathInt, -1),
            (Shr, 8, false, -1, 0, Ty::MathInt, 255),
            (Shr, 64, false, -1, 63, Ty::MathInt, 1),
            (Shr, 64, false, -1, 64, Ty::MathInt, 0),
            (Shr, 8, false, 0xfe, 257, u8_ty.clone(), 127),
            (BitAnd, 8, true, -34, 15, Ty::MathInt, 14),
            (BitAnd, 8, true, 0xff, -1, Ty::MathInt, -1),
            (BitAnd, 64, false, -1, -1, u8_ty, 255),
            (BitAnd, 64, false, -1, 0, Ty::MathInt, 0),
        ] {
            let ty = Ty::Int { bits, signed };
            let mut terms = TermTable::new();
            let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            let value = intern(&mut terms, TermOp::Var("x".into()), ty.clone(), vec![]);
            let constant = intern(&mut terms, TermOp::Int(rhs.into()), rhs_ty, vec![]);
            let want = intern(&mut terms, TermOp::Int(want.into()), ty.clone(), vec![]);
            let mut orders = vec![vec![value, constant]];
            if op == BitAnd {
                orders.push(vec![constant, value]);
            }
            let mut obligations = Vec::new();
            for args in orders {
                let result = intern(&mut terms, op.clone(), ty.clone(), args);
                let equals = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![result, want]);
                obligations.push(post(guard, equals));
            }
            let query = encode(&query(terms, obligations), CFG).unwrap();
            assert!(!query.body.contains("int2bv"), "{}", query.body);
            let solver = z3::Solver::new_for_logic("ALL").unwrap();
            let input = format_bigint(&x.into());
            solver
                .load_smtlib2(format!(
                    "{}(assert (= x {input}))\n{}",
                    query.body, query.goal
                ))
                .unwrap();
            assert_eq!(
                solver.check(),
                z3::SatResult::Unsat,
                "{op:?}, {ty:?}, x={x}, rhs={rhs}"
            );
        }
    }

    #[test]
    fn high_bit_of_bitwise_expression_matches_bitvectors() {
        for (signed, xor_width) in [(false, 4), (true, 4), (false, 3)] {
            let mut terms = TermTable::new();
            let word = Ty::Int { bits: 4, signed };
            let [x, y, z] = ["x", "y", "z"]
                .map(|name| intern(&mut terms, TermOp::Var(name.into()), word.clone(), vec![]));
            let not_x = intern(&mut terms, TermOp::BitNot, word.clone(), vec![x]);
            let left = intern(&mut terms, TermOp::BitAnd, word.clone(), vec![not_x, y]);
            let xor_ty = Ty::Int {
                bits: xor_width,
                signed: false,
            };
            let xor = intern(&mut terms, TermOp::BitXor, xor_ty, vec![x, y]);
            let right = intern(&mut terms, TermOp::BitAndNot, word.clone(), vec![xor, z]);
            let merged = intern(&mut terms, TermOp::BitOr, word.clone(), vec![left, right]);
            let shift = int(&mut terms, 3);
            let high = intern(&mut terms, TermOp::Shr, word, vec![merged, shift]);
            let pred = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![high]);
            let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            let mut vc = query(terms, vec![post(guard, pred)]);
            let xor = if xor_width == 4 {
                "(bvxor a b)"
            } else {
                "(bvand (bvxor a b) #x7)"
            };
            let set = if signed { "(- 1)" } else { "1" };
            vc.raws.push(raw(
                &format!(
                    "(let ((a ((_ int2bv 4) x)) (b ((_ int2bv 4) y)) (c ((_ int2bv 4) z)))
                    (let ((v (bvor (bvand (bvnot a) b) (bvand {xor} (bvnot c)))))
                        (= result (ite (= ((_ extract 3 3) v) #b1) {set} 0))))"
                ),
                "result",
            ));
            let q = encode(&vc, CFG).unwrap();
            assert!(q.body.contains("(ite (or (and (not "));
            let solver = z3::Solver::new_for_logic("ALL").unwrap();
            solver
                .load_smtlib2(format!("{}{}", q.body, q.goal))
                .unwrap();
            assert_eq!(solver.check(), z3::SatResult::Unsat);
        }
    }

    #[test]
    fn or_of_shifted_words_matches_bitvectors() {
        for (left, right, signed, swap, disjoint) in [
            (2, 2, false, false, true),
            (3, 2, false, true, true),
            (1, 2, false, false, false), // one bit overlaps
            (2, 2, true, true, false),   // arithmetic shift may sign-extend
        ] {
            let mut terms = TermTable::new();
            let ty = Ty::Int { bits: 4, signed };
            let [x, y] =
                ["x", "y"].map(|n| intern(&mut terms, TermOp::Var(n.into()), ty.clone(), vec![]));
            let k = int(&mut terms, left);
            let r = int(&mut terms, right);
            let hi = intern(&mut terms, TermOp::Shl, ty.clone(), vec![x, k]);
            let lo = intern(&mut terms, TermOp::Shr, ty.clone(), vec![y, r]);
            let args = if swap { vec![lo, hi] } else { vec![hi, lo] };
            let result = intern(&mut terms, TermOp::BitOr, ty, args);
            let pred = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![result]);
            let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            let mut vc = query(terms, vec![post(guard, pred)]);
            let shr = if signed { "bvashr" } else { "bvlshr" };
            let want = if signed {
                "(ite (< u 8) u (- u 16))"
            } else {
                "u"
            };
            vc.raws.push(raw(&format!(
                "(let ((v (bvor (bvshl ((_ int2bv 4) x) (_ bv{left} 4)) ({shr} ((_ int2bv 4) y) (_ bv{right} 4)))))
                    (let ((u (bv2nat v))) (= result {want})))"
            ), "result"));
            let q = encode(&vc, CFG).unwrap();
            assert_eq!(q.body.contains("(bv2nat (bvor"), !disjoint);
            let solver = z3::Solver::new_for_logic("ALL").unwrap();
            solver
                .load_smtlib2(format!("{}{}", q.body, q.goal))
                .unwrap();
            assert_eq!(solver.check(), z3::SatResult::Unsat);
        }
    }

    #[test]
    fn shifted_digit_or_agrees_with_word_or_for_all_four_bit_inputs() {
        for (signed, base, swap, shift_bits) in [
            (true, -3, false, 4),
            (true, 7, true, 4),
            (false, 14, true, 4),
            (true, 7, false, 8),
        ] {
            let mut terms = TermTable::new();
            let word = Ty::Int { bits: 4, signed };
            let shift_word = Ty::Int {
                bits: shift_bits,
                signed,
            };
            let h = intern(
                &mut terms,
                TermOp::Var("h".into()),
                shift_word.clone(),
                vec![],
            );
            let x = intern(&mut terms, TermOp::Var("x".into()), word.clone(), vec![]);
            let k = int(&mut terms, 2);
            let bias = int(&mut terms, base);
            let hi = intern(&mut terms, TermOp::Shl, shift_word, vec![h, k]);
            let lo = intern(&mut terms, TermOp::Sub, word.clone(), vec![x, bias]);
            let args = if swap { vec![lo, hi] } else { vec![hi, lo] };
            let packed = intern(&mut terms, TermOp::BitOr, word, args);
            let pred = intern(&mut terms, TermOp::Raw(RawId(0)), Ty::Bool, vec![packed]);
            let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            let mut vc = query(terms, vec![post(guard, pred)]);
            let bias = format_bigint(&base.into());
            let expected = if signed {
                "(ite (< u 8) u (- u 16))"
            } else {
                "u"
            };
            vc.raws.push(raw(&format!(
                "(let ((u (bv2nat (bvor (bvshl ((_ int2bv 4) h) #x2) (bvsub ((_ int2bv 4) x) ((_ int2bv 4) {bias})))))) (= packed {expected}))"
            ), "packed"));
            let encoded = encode(&vc, CFG).unwrap();
            assert_eq!(encoded.body.contains("(let ((lo (- x"), shift_bits == 4);
            let solver = z3::Solver::new_for_logic("ALL").unwrap();
            let (min, max) = if signed { ("(- 8)", 7) } else { ("0", 15) };
            solver
                .load_smtlib2(format!(
                    "{}(assert (and (<= {min} h {max}) (<= {min} x {max})))\n{}",
                    encoded.body, encoded.goal
                ))
                .unwrap();
            assert_eq!(solver.check(), z3::SatResult::Unsat);
        }
    }

    #[test]
    fn nested_shifted_digits_encode_the_previous_value_once() {
        let mut terms = TermTable::new();
        let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let x = intern(&mut terms, TermOp::Var("x".into()), I64, vec![]);
        let one = int(&mut terms, 1);
        let hi = intern(&mut terms, TermOp::Shl, I64, vec![x, one]);
        let mut value = x;
        for _ in 0..12 {
            let lo = intern(&mut terms, TermOp::Sub, I64, vec![value, one]);
            value = intern(&mut terms, TermOp::BitOr, I64, vec![hi, lo]);
        }
        let pred = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![value, one]);
        let encoded = encode(&query(terms, vec![post(guard, pred)]), CFG).unwrap();
        assert_eq!(encoded.body.matches("(let ((lo (- x").count(), 12);
    }

    #[test]
    fn shared_branch_results_grow_linearly() {
        let mut terms = TermTable::new();
        let cond = intern(&mut terms, TermOp::Var("c".into()), Ty::Bool, vec![]);
        let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let one = int(&mut terms, 1);
        let mut value = one;
        for _ in 0..12 {
            let inc = intern(&mut terms, TermOp::Add, I64, vec![value, one]);
            value = intern(&mut terms, TermOp::Ite, I64, vec![cond, inc, value]);
        }
        let pred = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![value, one]);
        let vc = VerificationConditions {
            applied_contracts: Default::default(),
            model_values: vec![],
            call_assumptions: vec![],
            spec: "shared".into(),
            terms,
            smt_defs: vec![],
            assumptions: vec![],
            raws: vec![],
            obligations: vec![post(guard, pred)],
        };
        let query = encode(&vc, CFG).unwrap();
        assert_eq!(query.body.matches("(ite ").count(), 12);
    }

    #[test]
    fn nested_quotients_and_remainders_encode_each_operand_once() {
        for op in [TermOp::Quo, TermOp::Rem] {
            let mut terms = TermTable::new();
            let vars = ["arg_x", "arg_y", "arg_z", "arg_w"]
                .map(|name| intern(&mut terms, TermOp::Var(name.into()), I64, vec![]));
            let result = vars[1..].iter().fold(vars[0], |lhs, &rhs| {
                intern(&mut terms, op.clone(), I64, vec![lhs, rhs])
            });
            let zero = int(&mut terms, 0);
            let pred = intern(&mut terms, TermOp::Eq, Ty::Bool, vec![result, zero]);
            let guard = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
            let vc = VerificationConditions {
                applied_contracts: Default::default(),
                model_values: vec![],
                call_assumptions: vec![],
                smt_defs: vec![],
                spec: "nested".into(),
                terms,
                raws: vec![],
                assumptions: vec![],
                obligations: vec![post(guard, pred)],
            };
            let query = encode(&vc, CFG).unwrap();
            let assertions: String = query
                .body
                .lines()
                .filter(|line| line.starts_with("(assert "))
                .collect();
            for name in ["arg_x", "arg_y", "arg_z", "arg_w"] {
                assert_eq!(assertions.matches(name).count(), 1, "{name}");
            }
        }
    }

    #[test]
    fn check_safety_false_excludes_trap_obligations_from_query() {
        let mut terms = TermTable::new();
        let t_true = intern(&mut terms, TermOp::Bool(true), Ty::Bool, vec![]);
        let t_false = intern(&mut terms, TermOp::Bool(false), Ty::Bool, vec![]);
        let trap_ob = Obligation {
            kind: ObligationKind::Trap(vcgen::ir::TrapKind::DivZero),
            guard: t_true,
            predicate: t_false,
            origin: dummy_origin(),
        };

        let vc = VerificationConditions {
            applied_contracts: Default::default(),
            model_values: vec![],
            call_assumptions: vec![],
            smt_defs: vec![],
            spec: "unchecked".into(),
            terms,
            raws: vec![],
            assumptions: vec![],
            obligations: vec![
                trap_ob,
                post(t_true, t_true),
                Obligation {
                    kind: ObligationKind::LoopExhaustion,
                    ..post(t_true, t_false)
                },
            ],
        };
        let unchecked = EncoderConfig {
            check_safety: false,
            ..CFG
        };
        let query = encode(&vc, unchecked).unwrap();
        assert_eq!(
            query
                .witnesses
                .iter()
                .map(|w| w.obligation)
                .collect::<Vec<_>>(),
            vec![ObligationId(1), ObligationId(2)]
        );
    }
}
