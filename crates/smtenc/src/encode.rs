//! Encoding of verification conditions into SMT-LIB2 text.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use tminus_ir::ir::{BindRole, TypeId};
use tminus_ir::term::{Term, TermId, TermOp, Ty};
use tminus_ir::{AssumptionId, ObligationId, ObligationKind, RawId, VerificationConditions};

use crate::arith::{encode_int_literal, wrap_for_type};
use crate::{EncodeError, EncoderConfig, SmtQuery, StringLiteral};

/// Uninterpreted SMT-LIB2 function name used for string lengths when byte sequences are not enabled.
pub const STRING_LEN: &str = "$str_len";

macro_rules! invalid_vc {
    ($($tt:tt)*) => {
        Err($crate::EncodeError::InvalidVc(format!($($tt)*)))
    };
}
pub(crate) use invalid_vc;

/// Encodes `vc` into an SMT-LIB2 [`SmtQuery`] under logic `ALL`.
///
/// This is a pure function with no I/O or global state. When `config.check_safety` is `false`,
/// trap obligations are excluded from [`SmtQuery::witnesses`] and [`SmtQuery::goal`].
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

fn format_byte_seq(hex: &str) -> String {
    if hex.is_empty() {
        return "(as seq.empty Str)".into();
    }
    let units: Vec<_> = (0..hex.len())
        .step_by(2)
        .map(|i| format!("(seq.unit #x{})", &hex[i..i + 2]))
        .collect();
    format!("(seq.++ (as seq.empty Str) {})", units.join(" "))
}

fn reserved_tokens(text: &str) -> impl Iterator<Item = String> + '_ {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '$' | '_' | '.')))
        .filter(|tok| {
            ["$term_", "$bv_", "$lit_", "$witness."]
                .iter()
                .any(|prefix| tok.starts_with(prefix))
        })
        .map(str::to_owned)
}

/// Tracks `$term_`, `$lit_`, and `$witness.` symbols so generated solver names never collide.
pub(crate) struct NameGen(HashSet<String>);

impl NameGen {
    fn from_vc(vc: &VerificationConditions) -> Self {
        let raw_texts = vc.raws.iter().flat_map(|raw| {
            std::iter::once(raw.text.as_str()).chain(raw.binds.iter().map(|b| b.name.as_str()))
        });
        let term_names = vc.terms.iter().filter_map(|(_, term)| match &term.op {
            TermOp::Var(name) | TermOp::Apply(name) => Some(name.as_str()),
            _ => None,
        });
        Self(
            vc.smt_defs
                .iter()
                .map(String::as_str)
                .chain(raw_texts)
                .chain(term_names)
                .flat_map(reserved_tokens)
                .collect(),
        )
    }

    pub(crate) fn fresh(&mut self, base: String) -> String {
        if self.0.insert(base.clone()) {
            return base;
        }
        (1..)
            .map(|i| format!("{base}.{i}"))
            .find(|c| self.0.insert(c.clone()))
            .unwrap()
    }
}

/// Harness-wide `define-fun` binding shared across `Raw` predicates.
#[derive(Clone, Copy)]
pub(crate) struct RawBinding {
    pub term: TermId,
    pub role: BindRole,
    pub ty: Option<TypeId>,
}

/// Postorder `Term` DAG encoder with dense `TermId`-indexed memoization and shared `$term_` defs.
pub(crate) struct TermEncoder<'a> {
    pub vc: &'a VerificationConditions,
    pub names: NameGen,
    byte_sequences: bool,
    memo: Vec<Option<String>>,
    pub(crate) bv_memo: HashMap<(TermId, u16), String>,
    pub(crate) used_bv: HashSet<TermId>,
    uses: Vec<u32>,
    sorts: BTreeSet<String>,
    decls: Vec<String>,
    pub(crate) binding_defs: Vec<String>,
    literals: Vec<StringLiteral>,
    functions: HashMap<String, (Vec<String>, String)>,
    pub raw_bindings: BTreeMap<String, RawBinding>,
}

impl<'a> TermEncoder<'a> {
    fn new(vc: &'a VerificationConditions) -> Self {
        let mut uses = vec![0u32; vc.terms.len()];
        for (_, term) in vc.terms.iter() {
            for &arg in &term.args {
                if let Some(u) = uses.get_mut(arg.index()) {
                    *u += 1;
                }
            }
        }
        Self {
            vc,
            names: NameGen::from_vc(vc),
            byte_sequences: vc
                .terms
                .iter()
                .any(|(_, term)| term.op == TermOp::StringConcat),
            memo: vec![None; vc.terms.len()],
            bv_memo: HashMap::new(),
            used_bv: HashSet::new(),
            uses,
            sorts: BTreeSet::new(),
            decls: Vec::new(),
            binding_defs: Vec::new(),
            literals: Vec::new(),
            functions: HashMap::new(),
            raw_bindings: BTreeMap::new(),
        }
    }

    fn encode_query(mut self, config: EncoderConfig) -> Result<SmtQuery, EncodeError> {
        let assumption_lines = self.encode_assumptions()?;
        let ob_exprs = self.encode_obligations(config)?;
        let built = self.build_witnesses(&ob_exprs)?;
        let body = self.render_body(&assumption_lines, &built.probe_lines);

        Ok(SmtQuery {
            string_literals: self.literals,
            spec: self.vc.spec.clone(),
            logic: "ALL".into(),
            body,
            goal: built.goal,
            probes: built.probes,
            witnesses: built.witnesses,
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
            .filter(|(_, ob)| config.check_safety || !matches!(ob.kind, ObligationKind::Trap(_)))
            .map(|(idx, ob)| Ok((ObligationId(idx as u32), self.encode_obligation(ob)?)))
            .collect()
    }

    fn render_literal_axioms(&self) -> Vec<String> {
        if self.byte_sequences {
            return self
                .literals
                .iter()
                .map(|lit| format!("(assert (= {} {}))", lit.name, format_byte_seq(&lit.hex)))
                .collect();
        }
        if self.literals.len() <= 1 {
            return vec![];
        }
        let names: Vec<_> = self.literals.iter().map(|lit| lit.name.as_str()).collect();
        vec![format!("(assert (distinct {}))", names.join(" "))]
    }

    fn render_len_axioms(&self) -> Vec<String> {
        if !self.functions.contains_key(STRING_LEN) {
            return vec![];
        }
        let lit_lens = self.literals.iter().map(|lit| {
            format!(
                "(assert (= ({STRING_LEN} {}) {}))",
                lit.name,
                lit.hex.len() / 2
            )
        });
        // A model may otherwise assign the default length zero to an unmeasured input.
        let Some(empty) = self.literals.iter().find(|lit| lit.hex.is_empty()) else {
            return lit_lens.collect();
        };
        let non_empty_vars =
            self.vc
                .terms
                .iter()
                .zip(&self.memo)
                .filter_map(|((_, term), name)| {
                    let name = name.as_deref()?;
                    (term.ty == Ty::Str && matches!(term.op, TermOp::Var(_))).then(|| {
                        format!(
                            "(assert (or (= {name} {}) (> ({STRING_LEN} {name}) 0)))",
                            empty.name
                        )
                    })
                });
        lit_lens.chain(non_empty_vars).collect()
    }

    fn render_body(&self, assumption_lines: &[String], probe_lines: &[String]) -> String {
        let sorts = self.sorts.iter().map(|sort| {
            if sort == "Str" && self.byte_sequences {
                return "(define-sort Str () (Seq (_ BitVec 8)))".into();
            }
            format!("(declare-sort {sort} 0)")
        });
        let decls = self
            .decls
            .iter()
            .chain(&self.vc.smt_defs)
            .chain(&self.binding_defs)
            .cloned();
        let lines: Vec<String> = sorts
            .chain(decls)
            .chain(self.render_literal_axioms())
            .chain(self.render_len_axioms())
            .chain(assumption_lines.iter().cloned())
            .chain(probe_lines.iter().cloned())
            .collect();
        if lines.is_empty() {
            return String::new();
        }
        format!("{}\n", lines.join("\n"))
    }

    pub(crate) fn term_at(&self, id: TermId) -> Result<&'a Term, EncodeError> {
        self.vc
            .term(id)
            .ok_or_else(|| EncodeError::InvalidVc(format!("TermId {} out of range", id.0)))
    }

    pub(crate) fn encoded(&self, id: TermId) -> &str {
        self.memo[id.index()].as_deref().unwrap()
    }

    pub(crate) fn use_count(&self, id: TermId) -> u32 {
        self.uses.get(id.index()).copied().unwrap_or(0)
    }

    /// Validates that `args` has length `N` and returns the fixed array of [`TermId`]s.
    pub(crate) fn fixed_ids<const N: usize>(&self, args: &[TermId]) -> Result<[TermId; N], EncodeError> {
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

    /// Maps `ty` to its SMT-LIB2 sort and records any uninterpreted sort declaration.
    pub(crate) fn sort_of(&mut self, ty: &Ty) -> Result<String, EncodeError> {
        match ty {
            Ty::Sort(name) if is_valid_smt_ident(name) => {
                self.sorts.insert(name.clone());
                Ok(name.clone())
            }
            Ty::Str => {
                self.sorts.insert("Str".into());
                Ok("Str".into())
            }
            Ty::Bool => Ok("Bool".into()),
            Ty::Int { .. } | Ty::MathInt => Ok("Int".into()),
            Ty::Array { index, elem } => Ok(format!(
                "(Array {} {})",
                self.sort_of(index)?,
                self.sort_of(elem)?
            )),
            other => Err(EncodeError::Unsupported(format!("SMT sort for {other:?}"))),
        }
    }

    pub(crate) fn encode_term(&mut self, id: TermId) -> Result<&str, EncodeError> {
        if self.memo.get(id.index()).is_some_and(Option::is_some) {
            return Ok(self.encoded(id));
        }
        let mut pending = vec![(id, false)];
        while let Some((next, ready)) = pending.pop() {
            if self.memo.get(next.index()).is_some_and(Option::is_some) {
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
                if hex.len() % 2 != 0 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return invalid_vc!("term {}: invalid hex string literal {hex:?}", id.0);
                }
                let name = self.names.fresh(format!("$lit_{}", id.0));
                self.encode_var(&name, &term.ty)?;
                self.literals.push(StringLiteral {
                    name: name.clone(),
                    hex: hex.clone(),
                });
                name
            }
            TermOp::Int(n) => encode_int_literal(n, &term.ty)?,
            TermOp::Bool(b) => b.to_string(),
            TermOp::Var(name) => self.encode_var(name, &term.ty)?,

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
                format!("((as const {}) {v})", self.sort_of(&term.ty)?)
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
            TermOp::StringLen if self.byte_sequences => self.app("seq.len", 1, &term.args)?,
            TermOp::StringLen => self.encode_application(STRING_LEN, id, term)?,
            TermOp::Apply(name) => self.encode_application(name, id, term)?,
            TermOp::Raw(raw_id) => self.encode_raw(*raw_id, &term.args)?,
        };

        if term.args.is_empty() || matches!(term.op, TermOp::Raw(_)) || self.use_count(id) <= 1 {
            self.memo[id.index()] = Some(expr);
            return Ok(());
        }
        let name = self.names.fresh(format!("$term_{}", id.0));
        let sort = self.sort_of(&term.ty)?;
        self.binding_defs
            .push(format!("(define-fun {name} () {sort} {expr})"));
        self.memo[id.index()] = Some(name);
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
            .map(|&a| self.sort_of(&self.term_at(a)?.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let sig = (domain, self.sort_of(&term.ty)?);
        match self.functions.get(name) {
            Some(prev) if prev != &sig => {
                return invalid_vc!(
                    "term {}: conflicting signature for {name}: {prev:?} and {sig:?}",
                    id.0
                );
            }
            Some(_) => {}
            None => {
                self.decls.push(format!(
                    "(declare-fun {name} ({}) {})",
                    sig.0.join(" "),
                    sig.1
                ));
                self.functions.insert(name.to_owned(), sig);
            }
        }
        if term.args.is_empty() {
            return Ok(name.to_owned());
        }
        Ok(format!("({name} {})", self.many(&term.args).join(" ")))
    }

    fn encode_var(&mut self, name: &str, ty: &Ty) -> Result<String, EncodeError> {
        if !is_valid_smt_ident(name) {
            return Err(EncodeError::InvalidBindingName(name.to_owned()));
        }
        let sort = self.sort_of(ty)?;
        self.decls.push(format!("(declare-const {name} {sort})"));
        Ok(name.to_owned())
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
        let sort = self.sort_of(&self.term_at(arg_id)?.ty)?;
        if matches!(bind.role, BindRole::Argument | BindRole::Result) {
            return Ok(Some(format!("({name} {})", self.encoded(arg_id))));
        }
        match self.raw_bindings.get(name) {
            Some(&prev) if prev.term == arg_id && prev.role == bind.role => Ok(None),
            Some(_) => Err(EncodeError::ConflictingBinding { name: name.clone() }),
            None => {
                let def = format!("(define-fun {name} () {sort} {})", self.encoded(arg_id));
                self.raw_bindings.insert(
                    name.clone(),
                    RawBinding {
                        term: arg_id,
                        role: bind.role,
                        ty: bind.ty,
                    },
                );
                self.binding_defs.push(def);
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

pub(crate) fn nary(op: &str, unit: &str, args: &[&str]) -> String {
    match args {
        [] => unit.to_owned(),
        [only] => (*only).to_owned(),
        _ => format!("({op} {})", args.join(" ")),
    }
}

fn is_valid_smt_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && !bytes[0].is_ascii_digit()
        && bytes
            .iter()
            .copied()
            .all(|b| b.is_ascii_alphanumeric() || b"~!@$%^&*_-+=<>.?/".contains(&b))
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
