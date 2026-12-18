//! Encoding of verification conditions into SMT-LIB2 text.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;

use tminus_ir::ir::{BindRole, TypeId};
use tminus_ir::term::{Term, TermId, TermOp, Ty};
use tminus_ir::{AssumptionId, ObligationId, ObligationKind, RawId, VerificationConditions};

use crate::arith::{encode_int_literal, wrap_for_type};
use crate::{EncodeError, EncoderConfig, SmtQuery};

pub const STRING_LEN: &str = "$str_len";

macro_rules! invalid_vc {
    ($($tt:tt)*) => {
        Err($crate::EncodeError::InvalidVc(format!($($tt)*)))
    };
}
pub(crate) use invalid_vc;

/// Encodes `vc` into an SMT-LIB2 query under logic `ALL`.
pub fn encode(vc: &VerificationConditions, config: EncoderConfig) -> Result<SmtQuery, EncodeError> {
    let mut enc = TermEncoder::new(vc);

    let mut assertions = String::new();
    for a in &vc.assumptions {
        writeln!(assertions, "(assert {})", enc.encode_term(a.term)?).unwrap();
    }

    let mut ob_exprs = Vec::with_capacity(vc.obligations.len());
    for (idx, ob) in vc.obligations.iter().enumerate() {
        if !config.check_safety && matches!(ob.kind, ObligationKind::Trap(_)) {
            continue;
        }
        let pred = enc.encode_term(ob.predicate)?.to_owned();
        let expr = if matches!(enc.term_at(ob.guard)?.op, TermOp::Bool(true)) {
            pred
        } else {
            format!("(=> {} {pred})", enc.encode_term(ob.guard)?)
        };
        ob_exprs.push((ObligationId(idx as u32), expr));
    }

    let (witnesses, probes, goal) = enc.build_witnesses(&ob_exprs, &mut assertions)?;

    let mut body = String::new();
    for sort in &enc.sorts {
        if sort == "Str" && enc.byte_sequences {
            writeln!(body, "(define-sort Str () (Seq (_ BitVec 8)))").unwrap();
        } else {
            writeln!(body, "(declare-sort {sort} 0)").unwrap();
        }
    }
    for decl in enc
        .decls
        .iter()
        .chain(&vc.smt_defs)
        .chain(&enc.binding_defs)
    {
        writeln!(body, "{decl}").unwrap();
    }
    if enc.byte_sequences {
        for (name, hex) in &enc.literals {
            if hex.is_empty() {
                writeln!(body, "(assert (= {name} (as seq.empty Str)))").unwrap();
            } else {
                write!(body, "(assert (= {name} (seq.++ (as seq.empty Str)").unwrap();
                for i in (0..hex.len()).step_by(2) {
                    write!(body, " (seq.unit #x{})", &hex[i..i + 2]).unwrap();
                }
                writeln!(body, ")))").unwrap();
            }
        }
    } else if enc.literals.len() > 1 {
        let names: Vec<_> = enc.literals.iter().map(|(n, _)| n.as_str()).collect();
        writeln!(body, "(assert (distinct {}))", names.join(" ")).unwrap();
    }
    if enc.functions.contains_key(STRING_LEN) {
        for (name, hex) in &enc.literals {
            writeln!(body, "(assert (= ({STRING_LEN} {name}) {}))", hex.len() / 2).unwrap();
        }
        // A model may otherwise assign the default length zero to an unmeasured input.
        if let Some((empty, _)) = enc.literals.iter().find(|(_, hex)| hex.is_empty()) {
            for ((_, term), name) in vc.terms.iter().zip(&enc.memo) {
                if term.ty == Ty::Str
                    && matches!(term.op, TermOp::Var(_))
                    && let Some(name) = name
                {
                    writeln!(
                        body,
                        "(assert (or (= {name} {empty}) (> ({STRING_LEN} {name}) 0)))"
                    )
                    .unwrap();
                }
            }
        }
    }
    body.push_str(&assertions);

    Ok(SmtQuery {
        string_literals: enc.literals,
        spec: vc.spec.clone(),
        logic: "ALL".into(),
        body,
        goal,
        probes,
        witnesses,
        assumptions: (0..vc.assumptions.len() as u32).map(AssumptionId).collect(),
        raws: (0..vc.raws.len() as u32).map(RawId).collect(),
        config,
    })
}

/// Tracks `$term_`, `$lit_`, and `$witness.` symbols so generated solver names never collide.
pub(crate) struct NameGen(HashSet<String>);

impl NameGen {
    fn from_vc(vc: &VerificationConditions) -> Self {
        let mut names = HashSet::new();
        let mut reserve = |text: &str| {
            for tok in
                text.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '$' | '_' | '.')))
            {
                if tok.starts_with("$term_")
                    || tok.starts_with("$bv_")
                    || tok.starts_with("$lit_")
                    || tok.starts_with("$witness.")
                {
                    names.insert(tok.to_owned());
                }
            }
        };
        vc.smt_defs.iter().for_each(|s| reserve(s));
        for raw in &vc.raws {
            reserve(&raw.text);
            raw.binds.iter().for_each(|b| reserve(&b.name));
        }
        for (_, term) in vc.terms.iter() {
            if let TermOp::Var(name) | TermOp::Apply(name) = &term.op {
                reserve(name);
            }
        }
        Self(names)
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
    literals: Vec<(String, String)>,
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

    pub(crate) fn term_at(&self, id: TermId) -> Result<&'a Term, EncodeError> {
        self.vc
            .terms
            .get(id)
            .ok_or_else(|| EncodeError::InvalidVc(format!("TermId {} out of range", id.0)))
    }

    pub(crate) fn encoded(&self, id: TermId) -> &str {
        self.memo[id.0 as usize].as_deref().unwrap()
    }

    pub(crate) fn use_count(&self, id: TermId) -> u32 {
        self.uses.get(id.0 as usize).copied().unwrap_or(0)
    }

    /// Borrows `N` child expressions already encoded by the postorder traversal.
    pub(crate) fn fixed<const N: usize>(&self, args: &[TermId]) -> Result<[&str; N], EncodeError> {
        let slice: &[TermId; N] = args.try_into().map_err(|_| {
            EncodeError::InvalidVc(format!("expected {N} term arguments, got {}", args.len()))
        })?;
        Ok(slice.map(|id| self.encoded(id)))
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
        if self.memo.get(id.0 as usize).is_none_or(Option::is_none) {
            let mut pending = vec![(id, false)];
            while let Some((next, ready)) = pending.pop() {
                if self.memo.get(next.0 as usize).is_some_and(Option::is_some) {
                    continue;
                }
                if ready {
                    self.encode_node(next)?;
                } else {
                    let term = self.term_at(next)?;
                    pending.push((next, true));
                    for &arg in term.args.iter().rev() {
                        if arg.0 >= next.0 {
                            return invalid_vc!("term dependency is not earlier than its use");
                        }
                        pending.push((arg, false));
                    }
                }
            }
        }
        Ok(self.encoded(id))
    }

    fn encode_node(&mut self, id: TermId) -> Result<(), EncodeError> {
        let term = self.term_at(id)?;
        let expr = match &term.op {
            TermOp::StringLiteral(hex) => {
                let name = self.names.fresh(format!("$lit_{}", id.0));
                self.encode_var(&name, &term.ty)?;
                self.literals.push((name.clone(), hex.clone()));
                name
            }
            TermOp::Int(n) => encode_int_literal(n, &term.ty)?,
            TermOp::Bool(b) => b.to_string(),
            TermOp::Var(name) => self.encode_var(name, &term.ty)?,

            TermOp::And => nary("and", "true", &self.many(&term.args)),
            TermOp::Or => nary("or", "false", &self.many(&term.args)),
            TermOp::Not => self.app("not", 1, &term.args)?,
            TermOp::Implies => self.app("=>", 2, &term.args)?,
            TermOp::Eq => {
                if let Some(bv_eq) = self.try_encode_bv_cmp(&term.op, &term.args)? {
                    bv_eq
                } else {
                    self.app("=", 2, &term.args)?
                }
            }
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
                if let Some(bv_cmp) = self.try_encode_bv_cmp(&term.op, &term.args)? {
                    bv_cmp
                } else {
                    self.app(
                        if term.op == TermOp::Lt { "<" } else { "<=" },
                        2,
                        &term.args,
                    )?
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

        let expr = if !term.args.is_empty()
            && !matches!(term.op, TermOp::Raw(_))
            && self.use_count(id) > 1
        {
            let name = self.names.fresh(format!("$term_{}", id.0));
            let sort = self.sort_of(&term.ty)?;
            self.binding_defs
                .push(format!("(define-fun {name} () {sort} {expr})"));
            name
        } else {
            expr
        };
        self.memo[id.0 as usize] = Some(expr);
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
        Ok(if term.args.is_empty() {
            name.to_owned()
        } else {
            format!("({name} {})", self.many(&term.args).join(" "))
        })
    }

    fn encode_var(&mut self, name: &str, ty: &Ty) -> Result<String, EncodeError> {
        if !is_valid_smt_ident(name) {
            return Err(EncodeError::InvalidBindingName(name.to_owned()));
        }
        let sort = self.sort_of(ty)?;
        self.decls.push(format!("(declare-const {name} {sort})"));
        Ok(name.to_owned())
    }

    fn encode_raw(&mut self, raw_id: RawId, args: &[TermId]) -> Result<String, EncodeError> {
        let raw =
            self.vc.raws.get(raw_id.0 as usize).ok_or_else(|| {
                EncodeError::InvalidVc(format!("RawId {} out of range", raw_id.0))
            })?;
        if raw.binds.len() != args.len() {
            return invalid_vc!(
                "raw bind count {} does not match arg count {}",
                raw.binds.len(),
                args.len()
            );
        }

        let mut locals = String::new();
        for (bind, &arg_id) in raw.binds.iter().zip(args) {
            let name = &bind.name;
            if !is_valid_smt_ident(name) {
                return Err(EncodeError::InvalidBindingName(name.clone()));
            }
            let sort = self.sort_of(&self.term_at(arg_id)?.ty)?;
            if matches!(bind.role, BindRole::Argument | BindRole::Result) {
                write!(locals, "({name} {})", self.encoded(arg_id)).unwrap();
                continue;
            }
            match self.raw_bindings.get(name) {
                Some(&prev) if prev.term == arg_id && prev.role == bind.role => {}
                Some(_) => return Err(EncodeError::ConflictingBinding { name: name.clone() }),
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
                }
            }
        }
        Ok(if locals.is_empty() {
            raw.text.clone()
        } else {
            format!("(let ({locals}) {})", raw.text)
        })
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
