//! Encoding of verification conditions into SMT-LIB2 text.

use std::collections::BTreeMap;

use tminus_ir::ir::{BindRole, TypeId};
use tminus_ir::term::{Term, TermId, TermOp, Ty, is_string_literal_hex};
use tminus_ir::{AssumptionId, ObligationId, ObligationKind, RawId, VerificationConditions};

use crate::arith::{BvCache, encode_int_literal, wrap_for_type};
use crate::decls::{NameGen, STRING_LEN, SmtDecls, is_valid_smt_ident, nary};
use crate::{EncodeError, EncoderConfig, SmtQuery};

macro_rules! invalid_vc {
    ($($tt:tt)*) => {
        Err($crate::EncodeError::InvalidVc(format!($($tt)*)))
    };
}
pub(crate) use invalid_vc;

/// Encodes `vc` into an SMT-LIB2 [`SmtQuery`] under logic `ALL`.
///
/// This is a pure function with no I/O or global state. When `config.check_safety` is `false`,
/// ordinary safety trap obligations are excluded from [`SmtQuery::witnesses`] and [`SmtQuery::goal`].
///
/// # Errors
///
/// Returns [`EncodeError`] if `vc` contains:
/// - out-of-range [`TermId`] or [`RawId`] references, non-topological term dependencies,
///   arity/type mismatches, or malformed hex string literals ([`EncodeError::InvalidVc`]),
/// - invalid SMT-LIB2 simple-symbol names ([`EncodeError::InvalidBindingName`]),
/// - conflicting raw bindings for the same symbol ([`EncodeError::ConflictingBinding`]), or
/// - unsupported term sorts ([`EncodeError::Unsupported`]).
pub fn encode(vc: &VerificationConditions, config: EncoderConfig) -> Result<SmtQuery, EncodeError> {
    TermEncoder::new(vc).encode_query(config)
}

/// Standalone assertions sharing the declarations of a failed query.
pub struct PredicateChecks {
    pub declarations: String,
    pub predicates: Vec<(RawId, String)>,
}

/// Rebuilds the declarations with fresh constants in place of raw expressions,
/// so one invalid predicate cannot contaminate another predicate's bindings.
pub fn predicate_checks(
    vc: &VerificationConditions,
    config: EncoderConfig,
) -> Result<PredicateChecks, EncodeError> {
    let mut encoder = TermEncoder::new(vc);
    encoder.predicate_checks = Some(Vec::new());
    encoder.encode_assumptions()?;
    let obligations = encoder.encode_obligations(config)?;
    encoder.build_witnesses(&obligations)?;
    Ok(PredicateChecks {
        declarations: encoder.decls.render_body(vc, &encoder.cache.memo, &[], &[]),
        predicates: encoder.predicate_checks.unwrap(),
    })
}

/// Harness-wide `define-fun` binding shared across `Raw` predicates.
#[derive(Clone, Copy)]
pub(crate) struct RawBinding {
    pub term: TermId,
    pub role: BindRole,
    pub ty: Option<TypeId>,
}

/// Dense `TermId`-indexed memoization and use-count table for DAG sharing.
pub(crate) struct TermCache {
    memo: Vec<Option<String>>,
    uses: Vec<u32>,
}

impl TermCache {
    fn from_vc(vc: &VerificationConditions) -> Self {
        let mut uses = vec![0u32; vc.terms.len()];
        for (_, term) in vc.terms.iter() {
            for &arg in &term.args {
                if let Some(u) = uses.get_mut(arg.index()) {
                    *u += 1;
                }
            }
        }
        Self {
            memo: vec![None; vc.terms.len()],
            uses,
        }
    }

    fn is_encoded(&self, id: TermId) -> bool {
        self.memo.get(id.index()).is_some_and(Option::is_some)
    }

    fn encoded(&self, id: TermId) -> &str {
        self.memo[id.index()].as_deref().unwrap()
    }

    fn insert(&mut self, id: TermId, expr: String) {
        self.memo[id.index()] = Some(expr);
    }

    pub(crate) fn is_shared(&self, id: TermId) -> bool {
        self.uses.get(id.index()).copied().unwrap_or(0) > 1
    }
}

/// Postorder `Term` DAG encoder coordinating memoization, declarations, and raw bindings.
pub(crate) struct TermEncoder<'a> {
    pub vc: &'a VerificationConditions,
    pub names: NameGen,
    pub(crate) decls: SmtDecls,
    pub(crate) cache: TermCache,
    pub(crate) bv: BvCache,
    predicate_checks: Option<Vec<(RawId, String)>>,
    pub raw_bindings: BTreeMap<String, RawBinding>,
}

impl<'a> TermEncoder<'a> {
    fn new(vc: &'a VerificationConditions) -> Self {
        let byte_sequences = vc.terms.iter().any(|(_, term)| {
            matches!(
                term.op,
                TermOp::StringConcat | TermOp::StringIndex | TermOp::StringSlice
            )
        });
        Self {
            vc,
            names: NameGen::from_vc(vc),
            decls: SmtDecls::new(byte_sequences),
            cache: TermCache::from_vc(vc),
            bv: BvCache::default(),
            predicate_checks: None,
            raw_bindings: BTreeMap::new(),
        }
    }

    fn encode_query(mut self, config: EncoderConfig) -> Result<SmtQuery, EncodeError> {
        let assumption_lines = self.encode_assumptions()?;
        let ob_exprs = self.encode_obligations(config)?;
        let built = self.build_witnesses(&ob_exprs)?;
        let body = self.decls.render_body(
            self.vc,
            &self.cache.memo,
            &assumption_lines,
            &built.probe_lines,
        );

        Ok(SmtQuery {
            string_literals: self.decls.into_literals(),
            spec: self.vc.spec.clone(),
            logic: "ALL".into(),
            body,
            goal: built.goal,
            probes: built.probes,
            witnesses: built.witnesses,
            replay: built.replay,
            assumptions: (0..self.vc.assumptions.len() as u32)
                .map(AssumptionId)
                .collect(),
            raws: (0..self.vc.raws.len() as u32).map(RawId).collect(),
            config,
        })
    }

    fn encode_assumptions(&mut self) -> Result<Vec<String>, EncodeError> {
        self.vc
            .assumptions
            .iter()
            .map(|a| Ok(format!("(assert {})", self.encode_term(a.term)?)))
            .collect()
    }

    fn encode_obligation(&mut self, ob: &tminus_ir::Obligation) -> Result<String, EncodeError> {
        let pred = self.encode_term(ob.predicate)?.to_owned();
        if matches!(self.term_at(ob.guard)?.op, TermOp::Bool(true)) {
            return Ok(pred);
        }
        Ok(format!("(=> {} {pred})", self.encode_term(ob.guard)?))
    }

    fn encode_obligations(
        &mut self,
        config: EncoderConfig,
    ) -> Result<Vec<(ObligationId, String)>, EncodeError> {
        self.vc
            .obligations
            .iter()
            .enumerate()
            .filter(|(_, ob)| {
                config.check_safety
                    || !matches!(ob.kind, ObligationKind::Trap(_))
                    || ob.kind.is_unsupported()
            })
            .map(|(idx, ob)| Ok((ObligationId(idx as u32), self.encode_obligation(ob)?)))
            .collect()
    }

    pub(crate) fn term_at(&self, id: TermId) -> Result<&'a Term, EncodeError> {
        self.vc
            .term(id)
            .ok_or_else(|| EncodeError::InvalidVc(format!("TermId {} out of range", id.0)))
    }

    pub(crate) fn encoded(&self, id: TermId) -> &str {
        self.cache.encoded(id)
    }

    /// Validates that `args` has length `N` and returns the fixed array of [`TermId`]s.
    pub(crate) fn fixed_ids<const N: usize>(
        &self,
        args: &[TermId],
    ) -> Result<[TermId; N], EncodeError> {
        args.try_into().map_err(|_| {
            EncodeError::InvalidVc(format!("expected {N} term arguments, got {}", args.len()))
        })
    }

    /// Borrows `N` child expressions already encoded by the postorder traversal.
    pub(crate) fn fixed<const N: usize>(&self, args: &[TermId]) -> Result<[&str; N], EncodeError> {
        Ok(self.fixed_ids(args)?.map(|id| self.encoded(id)))
    }

    fn many(&self, args: &[TermId]) -> Vec<&str> {
        args.iter().map(|&id| self.encoded(id)).collect()
    }

    fn app(&self, sym: &str, want: usize, args: &[TermId]) -> Result<String, EncodeError> {
        if args.len() != want {
            return invalid_vc!("expected {want} term arguments, got {}", args.len());
        }
        Ok(format!("({sym} {})", self.many(args).join(" ")))
    }

    pub(crate) fn encode_term(&mut self, id: TermId) -> Result<&str, EncodeError> {
        if self.cache.is_encoded(id) {
            return Ok(self.encoded(id));
        }
        let mut pending = vec![(id, false)];
        while let Some((next, ready)) = pending.pop() {
            if self.cache.is_encoded(next) {
                continue;
            }
            if ready {
                self.encode_node(next)?;
                continue;
            }
            let term = self.term_at(next)?;
            pending.push((next, true));
            for &arg in term.args.iter().rev() {
                if arg.0 >= next.0 {
                    return invalid_vc!("term dependency is not earlier than its use");
                }
                pending.push((arg, false));
            }
        }
        Ok(self.encoded(id))
    }

    fn encode_node(&mut self, id: TermId) -> Result<(), EncodeError> {
        let term = self.term_at(id)?;
        let expr = match &term.op {
            TermOp::StringLiteral(hex) => {
                if term.ty != Ty::Str || !term.args.is_empty() {
                    return invalid_vc!(
                        "term {}: expected a nullary string literal of type Str",
                        id.0
                    );
                }
                if !is_string_literal_hex(hex) {
                    return invalid_vc!("term {}: invalid hex string literal {hex:?}", id.0);
                }
                let name = self.names.fresh(format!("$lit_{}", id.0));
                self.decls.declare_const(&name, &term.ty)?;
                self.decls.add_literal(name.clone(), hex.clone());
                name
            }
            TermOp::Int(n) => encode_int_literal(n, &term.ty)?,
            TermOp::Bool(b) => b.to_string(),
            TermOp::Var(name) => self.decls.declare_const(name, &term.ty)?,

            TermOp::And => nary("and", "true", &self.many(&term.args)),
            TermOp::Or => nary("or", "false", &self.many(&term.args)),
            TermOp::Not => self.app("not", 1, &term.args)?,
            TermOp::Implies => self.app("=>", 2, &term.args)?,
            TermOp::Eq => match self.try_encode_bv_cmp(&term.op, &term.args)? {
                Some(bv_eq) => bv_eq,
                None => self.app("=", 2, &term.args)?,
            },
            TermOp::Select => self.app("select", 2, &term.args)?,
            TermOp::Ite => self.app("ite", 3, &term.args)?,
            TermOp::Store => self.app("store", 3, &term.args)?,
            TermOp::Lt | TermOp::Le => {
                for &arg in &term.args {
                    let ty = &self.term_at(arg)?.ty;
                    if !matches!(ty, Ty::MathInt | Ty::Int { .. }) {
                        return invalid_vc!(
                            "term {}: {:?} requires integer operands, operand {} has type {ty:?}",
                            id.0,
                            term.op,
                            arg.0
                        );
                    }
                }
                match self.try_encode_bv_cmp(&term.op, &term.args)? {
                    Some(bv_cmp) => bv_cmp,
                    None => {
                        let sym = if term.op == TermOp::Lt { "<" } else { "<=" };
                        self.app(sym, 2, &term.args)?
                    }
                }
            }

            TermOp::Neg => wrap_for_type(self.app("-", 1, &term.args)?, &term.ty)?,
            TermOp::Add => wrap_for_type(self.app("+", 2, &term.args)?, &term.ty)?,
            TermOp::Sub => wrap_for_type(self.app("-", 2, &term.args)?, &term.ty)?,
            TermOp::Mul => wrap_for_type(self.app("*", 2, &term.args)?, &term.ty)?,
            TermOp::Quo => self.encode_quo(term)?,
            TermOp::Rem => self.encode_rem(term)?,
            TermOp::Convert => {
                let [a] = self.fixed(&term.args)?;
                wrap_for_type(a.to_owned(), &term.ty)?
            }

            TermOp::ConstArray => {
                let [v] = self.fixed(&term.args)?;
                let v = v.to_owned();
                format!("((as const {}) {v})", self.decls.sort_of(&term.ty)?)
            }
            TermOp::DomainArray => {
                let [raw] = self.fixed(&term.args)?;
                let Ty::Array { elem, .. } = &term.ty else {
                    return Err(EncodeError::InvalidVc(
                        "DomainArray expects array type".into(),
                    ));
                };
                let wrapped = wrap_for_type("(select a i)".to_owned(), elem)?;
                format!("(let ((a {raw})) (lambda ((i Int)) {wrapped}))")
            }
            TermOp::SliceView => {
                let [backing, empty, offset, len, _] = self.fixed(&term.args)?;
                format!(
                    "(let ((a {backing}) (z {empty}) (off {offset}) (n {len})) (lambda ((i Int)) (ite (and (<= 0 i) (< i n)) (select a (+ off i)) (select z i))))"
                )
            }
            TermOp::SliceCopy => {
                let [src, dst, from, to, count] = self.fixed(&term.args)?;
                format!(
                    "(let ((a {src}) (b {dst}) (x {from}) (y {to}) (n {count})) (lambda ((i Int)) (ite (and (<= y i) (< i (+ y n))) (select a (+ x (- i y))) (select b i))))"
                )
            }

            TermOp::BitAnd
            | TermOp::BitOr
            | TermOp::BitXor
            | TermOp::BitAndNot
            | TermOp::Shl
            | TermOp::Shr => self.encode_bit_op(id, term)?,
            TermOp::BitNot => self.encode_bit_not(term)?,

            TermOp::StringConcat => self.app("seq.++", 2, &term.args)?,
            TermOp::StringIndex => {
                let [s, i] = self.fixed(&term.args)?;
                format!("(bv2int (seq.nth {s} {i}))")
            }
            TermOp::StringSlice => {
                let [s, lo, hi] = self.fixed(&term.args)?;
                format!("(seq.extract {s} {lo} (- {hi} {lo}))")
            }
            TermOp::StringLen if self.decls.byte_sequences() => {
                self.app("seq.len", 1, &term.args)?
            }
            TermOp::StringLen => self.encode_application(STRING_LEN, id, term)?,
            TermOp::Apply(name) => self.encode_application(name, id, term)?,
            TermOp::Raw(raw_id) => {
                let expr = self.encode_raw(*raw_id, &term.args)?;
                if let Some(checks) = &mut self.predicate_checks {
                    let name = self.names.fresh(format!("$term_{}", id.0));
                    self.decls.declare_const(&name, &term.ty)?;
                    checks.push((*raw_id, format!("(assert (= {name} {expr}))")));
                    name
                } else {
                    expr
                }
            }
        };

        if term.args.is_empty() || matches!(term.op, TermOp::Raw(_)) || !self.cache.is_shared(id) {
            self.cache.insert(id, expr);
            return Ok(());
        }
        let name = self.names.fresh(format!("$term_{}", id.0));
        let sort = self.decls.sort_of(&term.ty)?;
        self.decls.define_fun(&name, &sort, &expr);
        self.cache.insert(id, name);
        Ok(())
    }

    fn encode_application(
        &mut self,
        name: &str,
        id: TermId,
        term: &Term,
    ) -> Result<String, EncodeError> {
        if !is_valid_smt_ident(name) {
            return Err(EncodeError::InvalidBindingName(name.to_owned()));
        }
        let domain = term
            .args
            .iter()
            .map(|&a| self.decls.sort_of(&self.term_at(a)?.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let sig = (domain, self.decls.sort_of(&term.ty)?);
        self.decls.declare_fun(name, sig, id)?;
        if term.args.is_empty() {
            return Ok(name.to_owned());
        }
        Ok(format!("({name} {})", self.many(&term.args).join(" ")))
    }

    fn bind_raw_arg(
        &mut self,
        bind: &tminus_ir::RawBind,
        arg_id: TermId,
    ) -> Result<Option<String>, EncodeError> {
        let name = &bind.name;
        if !is_valid_smt_ident(name) {
            return Err(EncodeError::InvalidBindingName(name.clone()));
        }
        let sort = self.decls.sort_of(&self.term_at(arg_id)?.ty)?;
        if matches!(bind.role, BindRole::Argument | BindRole::Result) {
            return Ok(Some(format!("({name} {})", self.encoded(arg_id))));
        }
        match self.raw_bindings.get(name) {
            Some(&prev) if prev.term == arg_id && prev.role == bind.role => Ok(None),
            Some(_) => Err(EncodeError::ConflictingBinding { name: name.clone() }),
            None => {
                self.decls
                    .define_fun(name, &sort, self.cache.encoded(arg_id));
                self.raw_bindings.insert(
                    name.clone(),
                    RawBinding {
                        term: arg_id,
                        role: bind.role,
                        ty: bind.ty,
                    },
                );
                Ok(None)
            }
        }
    }

    fn encode_raw(&mut self, raw_id: RawId, args: &[TermId]) -> Result<String, EncodeError> {
        let raw = self
            .vc
            .raw(raw_id)
            .ok_or_else(|| EncodeError::InvalidVc(format!("RawId {} out of range", raw_id.0)))?;
        if raw.binds.len() != args.len() {
            return invalid_vc!(
                "raw bind count {} does not match arg count {}",
                raw.binds.len(),
                args.len()
            );
        }

        let locals: Vec<String> = raw
            .binds
            .iter()
            .zip(args)
            .filter_map(|(bind, &arg_id)| self.bind_raw_arg(bind, arg_id).transpose())
            .collect::<Result<_, _>>()?;
        if locals.is_empty() {
            return Ok(raw.text.clone());
        }
        Ok(format!("(let ({}) {})", locals.join(""), raw.text))
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
