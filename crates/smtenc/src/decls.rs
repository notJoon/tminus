//! SMT-LIB2 symbol generation, declarations, string literal axioms, and body rendering.

use std::collections::{BTreeSet, HashMap, HashSet};

use tminus_ir::VerificationConditions;
use tminus_ir::term::{TermId, TermOp, Ty};

use crate::encode::invalid_vc;
use crate::{EncodeError, StringLiteral};

/// Uninterpreted SMT-LIB2 function name used for string lengths when byte sequences are not enabled.
pub const STRING_LEN: &str = "$str_len";

/// Tracks `$term_`, `$bv_`, `$lit_`, and `$witness.` symbols so generated solver names never collide.
pub(crate) struct NameGen(HashSet<String>);

impl NameGen {
    pub(crate) fn from_vc(vc: &VerificationConditions) -> Self {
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

/// Accumulated SMT-LIB2 sorts, declarations, shared definitions, and string literals.
pub(crate) struct SmtDecls {
    byte_sequences: bool,
    sorts: BTreeSet<String>,
    decls: Vec<String>,
    defs: Vec<String>,
    literals: Vec<StringLiteral>,
    functions: HashMap<String, (Vec<String>, String)>,
}

impl SmtDecls {
    pub(crate) fn new(byte_sequences: bool) -> Self {
        Self {
            byte_sequences,
            sorts: BTreeSet::new(),
            decls: Vec::new(),
            defs: Vec::new(),
            literals: Vec::new(),
            functions: HashMap::new(),
        }
    }

    pub(crate) fn byte_sequences(&self) -> bool {
        self.byte_sequences
    }

    pub(crate) fn add_literal(&mut self, name: String, hex: String) {
        self.literals.push(StringLiteral { name, hex });
    }

    pub(crate) fn into_literals(self) -> Vec<StringLiteral> {
        self.literals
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

    pub(crate) fn declare_const(&mut self, name: &str, ty: &Ty) -> Result<String, EncodeError> {
        if !is_valid_smt_ident(name) {
            return Err(EncodeError::InvalidBindingName(name.to_owned()));
        }
        let sort = self.sort_of(ty)?;
        self.decls.push(format!("(declare-const {name} {sort})"));
        Ok(name.to_owned())
    }

    pub(crate) fn declare_fun(
        &mut self,
        name: &str,
        sig: (Vec<String>, String),
        term_id: TermId,
    ) -> Result<(), EncodeError> {
        match self.functions.get(name) {
            Some(prev) if prev != &sig => {
                invalid_vc!(
                    "term {}: conflicting signature for {name}: {prev:?} and {sig:?}",
                    term_id.0
                )
            }
            Some(_) => Ok(()),
            None => {
                self.decls.push(format!(
                    "(declare-fun {name} ({}) {})",
                    sig.0.join(" "),
                    sig.1
                ));
                self.functions.insert(name.to_owned(), sig);
                Ok(())
            }
        }
    }

    pub(crate) fn define_fun(&mut self, name: &str, sort: &str, expr: &str) {
        self.defs
            .push(format!("(define-fun {name} () {sort} {expr})"));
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

    fn render_len_axioms(
        &self,
        vc: &VerificationConditions,
        memo: &[Option<String>],
    ) -> Vec<String> {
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
        let non_empty_vars = vc.terms.iter().zip(memo).filter_map(|((_, term), name)| {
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

    pub(crate) fn render_body(
        &self,
        vc: &VerificationConditions,
        memo: &[Option<String>],
        assumption_lines: &[String],
        probe_lines: &[String],
    ) -> String {
        let sorts = self.sorts.iter().map(|sort| {
            if sort == "Str" && self.byte_sequences {
                return "(define-sort Str () (Seq (_ BitVec 8)))".into();
            }
            format!("(declare-sort {sort} 0)")
        });

        // xxx: i'm not sure is this the best implementation.

        let decls = self
            .decls
            .iter()
            .chain(&vc.smt_defs)
            .chain(&self.defs)
            .cloned();
        let lines: Vec<String> = sorts
            .chain(decls)
            .chain(self.render_literal_axioms())
            .chain(self.render_len_axioms(vc, memo))
            .chain(assumption_lines.iter().cloned())
            .chain(probe_lines.iter().cloned())
            .collect();

        if lines.is_empty() {
            return String::new();
        }

        format!("{}\n", lines.join("\n"))
    }
}

pub(crate) fn nary(op: &str, unit: &str, args: &[&str]) -> String {
    match args {
        [] => unit.to_owned(),
        [only] => (*only).to_owned(),
        _ => format!("({op} {})", args.join(" ")),
    }
}

pub(crate) fn is_valid_smt_ident(s: &str) -> bool {
    let bytes = s.as_bytes();

    // TODO: hard to read condition.
    !bytes.is_empty()
        && !bytes[0].is_ascii_digit()
        && bytes
            .iter()
            .copied()
            .all(|b| b.is_ascii_alphanumeric() || b"~!@$%^&*_-+=<>.?/".contains(&b))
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
