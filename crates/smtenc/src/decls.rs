//! SMT-LIB2 symbol generation, declarations, string literal axioms, and body rendering.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write;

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

    fn write_literal_axioms(&self, body: &mut String) {
        if self.byte_sequences {
            for lit in &self.literals {
                write!(body, "(assert (= {} ", lit.name).unwrap();
                write_byte_seq(body, &lit.hex);
                body.push_str("))\n");
            }
        } else if self.literals.len() > 1 {
            body.push_str("(assert (distinct");
            for lit in &self.literals {
                body.push(' ');
                body.push_str(&lit.name);
            }
            body.push_str("))\n");
        }
    }

    fn write_len_axioms(
        &self,
        body: &mut String,
        vc: &VerificationConditions,
        memo: &[Option<String>],
    ) {
        if !self.functions.contains_key(STRING_LEN) {
            return;
        }
        for lit in &self.literals {
            writeln!(
                body,
                "(assert (= ({STRING_LEN} {}) {}))",
                lit.name,
                lit.hex.len() / 2
            )
            .unwrap();
        }
        // A model may otherwise assign the default length zero to an unmeasured input.
        let Some(empty) = self.literals.iter().find(|lit| lit.hex.is_empty()) else {
            return;
        };
        for ((_, term), name) in vc.terms.iter().zip(memo) {
            if term.ty == Ty::Str
                && matches!(term.op, TermOp::Var(_))
                && let Some(name) = name
            {
                writeln!(
                    body,
                    "(assert (or (= {name} {}) (> ({STRING_LEN} {name}) 0)))",
                    empty.name
                )
                .unwrap();
            }
        }
    }

    pub(crate) fn render_body(
        &self,
        vc: &VerificationConditions,
        memo: &[Option<String>],
        assumption_lines: &[String],
        probe_lines: &[String],
    ) -> String {
        let mut body = String::new();
        for sort in &self.sorts {
            if sort == "Str" && self.byte_sequences {
                body.push_str("(define-sort Str () (Seq (_ BitVec 8)))\n");
            } else {
                writeln!(body, "(declare-sort {sort} 0)").unwrap();
            }
        }
        for line in self.decls.iter().chain(&vc.smt_defs).chain(&self.defs) {
            body.push_str(line);
            body.push('\n');
        }
        self.write_literal_axioms(&mut body);
        self.write_len_axioms(&mut body, vc, memo);
        for line in assumption_lines.iter().chain(probe_lines) {
            body.push_str(line);
            body.push('\n');
        }
        body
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

fn write_byte_seq(body: &mut String, hex: &str) {
    if hex.is_empty() {
        body.push_str("(as seq.empty Str)");
        return;
    }
    body.push_str("(seq.++ (as seq.empty Str)");
    for i in (0..hex.len()).step_by(2) {
        write!(body, " (seq.unit #x{})", &hex[i..i + 2]).unwrap();
    }
    body.push(')');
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
