//! Witness probe deduplication and obligation reachability collection.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

use indexmap::IndexSet;
use tminus_ir::ir::BindRole;
use tminus_ir::term::{TermId, TermOp};
use tminus_ir::{ContractWitness, ObligationId, WitnessScope};

use crate::encode::{TermEncoder, nary};
use crate::{EncodeError, Witness, WitnessSource, WitnessValue};

/// Deduplicates `(expr, sort)` pairs into 0-based `$witness.N` probe indices.
#[derive(Default)]
struct Probes(IndexSet<(String, String)>);

impl Probes {
    fn add(&mut self, expr: &str, sort: impl Into<String>) -> usize {
        self.0.insert_full((expr.to_owned(), sort.into())).0
    }

    fn term(&mut self, enc: &mut TermEncoder<'_>, id: TermId) -> Result<usize, EncodeError> {
        let sort = enc.sort_of(&enc.term_at(id)?.ty)?;
        Ok(self.add(enc.encode_term(id)?, sort))
    }
}

impl TermEncoder<'_> {
    /// Collects reachable bindings and model values per obligation, emitting probe defs and the negated goal.
    pub(crate) fn build_witnesses(
        &mut self,
        obligations: &[(ObligationId, String)],
        probe_defs: &mut String,
    ) -> Result<(Vec<Witness>, Vec<String>, String), EncodeError> {
        let vc = self.vc;
        let mut contracts = HashMap::<TermId, Vec<TermId>>::new();
        for &ContractWitness { result, predicate } in vc.applied_contracts.values().flatten() {
            contracts.entry(result).or_default().push(predicate);
        }

        let mut pre_names = HashMap::<TermId, Vec<String>>::new();
        for (name, bind) in &self.raw_bindings {
            if matches!(bind.role, BindRole::Pre | BindRole::PreObserve)
                && !matches!(
                    self.term_at(bind.term)?.op,
                    TermOp::Int(_) | TermOp::Bool(_) | TermOp::StringLiteral(_)
                )
            {
                pre_names.entry(bind.term).or_default().push(name.clone());
            }
        }

        let mut counts = HashMap::<&str, usize>::new();
        let mut model_names = Vec::with_capacity(vc.model_values.len());
        let mut model_indices = HashMap::<TermId, Vec<usize>>::new();
        let mut inputs = Vec::new();
        let mut claims = HashMap::<usize, Vec<usize>>::new();
        for (i, v) in vc.model_values.iter().enumerate() {
            match v.scope {
                WitnessScope::Input => inputs.push(i),
                WitnessScope::Claim(index) => claims.entry(index).or_default().push(i),
                WitnessScope::Reachable => {}
            }
            if !matches!(v.scope, WitnessScope::Reachable) {
                model_names.push(v.name.clone());
                continue;
            }
            let n = counts.entry(&v.name).or_default();
            *n += 1;
            model_names.push(if *n == 1 {
                v.name.clone()
            } else {
                format!("{} (call {n})", v.name)
            });
            model_indices.entry(v.term).or_default().push(i);
        }

        let mut probes = Probes::default();
        let mut visited = vec![false; vc.terms.len()];
        let mut pending = Vec::new();
        let mut witnesses = Vec::with_capacity(obligations.len());

        for (id, expr) in obligations {
            let ob = &vc.obligations[id.0 as usize];
            visited.fill(false);
            let (mut models, mut names) = (Vec::new(), BTreeSet::new());
            pending.extend([ob.guard, ob.predicate]);

            while let Some(term) = pending.pop() {
                let node = self.term_at(term)?;
                if std::mem::replace(&mut visited[term.0 as usize], true) {
                    continue;
                }
                if let Some(pre) = pre_names.get(&term) {
                    names.extend(pre.iter().cloned());
                }
                if let Some(indices) = model_indices.get(&term) {
                    models.extend_from_slice(indices);
                }
                if let Some(extra) = contracts.get(&term) {
                    pending.extend(extra);
                }
                if let TermOp::Raw(raw) = node.op {
                    for (bind, &arg) in vc.raws[raw.0 as usize].binds.iter().zip(&node.args) {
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
                if let Some(&bind) = self.raw_bindings.get(&name) {
                    let term = self.term_at(bind.term)?;
                    let source = if term.op == TermOp::SliceView
                        && let Some(ty) = bind.ty
                    {
                        let [_, _, _, len, non_nil] = term.args[..] else {
                            return Err(EncodeError::InvalidVc("slice view arity".into()));
                        };
                        WitnessSource::Slice {
                            ty,
                            len: probes.term(self, len)?,
                            non_nil: probes.term(self, non_nil)?,
                        }
                    } else {
                        WitnessSource::Binding(bind.ty)
                    };
                    values.push(WitnessValue {
                        source,
                        name,
                        probe: probes.term(self, bind.term)?,
                    });
                }
            }
            models.extend_from_slice(&inputs);
            if let Some(indices) = claims.get(&(id.0 as usize)) {
                models.extend_from_slice(indices);
            }
            models.sort_unstable();
            for i in models {
                let v = &vc.model_values[i];
                let probe = probes.term(self, v.term)?;
                let guard = probes.add(self.encode_term(v.active)?, "Bool");
                values.push(WitnessValue {
                    source: WitnessSource::Execution { ty: v.ty, guard },
                    name: model_names[i].clone(),
                    probe,
                });
            }
            witnesses.push(Witness {
                obligation: *id,
                holds: probes.add(expr, "Bool"),
                values,
            });
        }

        let mut probe_names = Vec::with_capacity(probes.0.len());
        for (i, (expr, sort)) in probes.0.into_iter().enumerate() {
            let name = self.names.fresh(format!("$witness.{i}"));
            writeln!(
                probe_defs,
                "(declare-const {name} {sort})\n(assert (= {name} {expr}))"
            )
            .unwrap();
            probe_names.push(name);
        }
        let goal = violation_goal(&witnesses, &probe_names);
        Ok((witnesses, probe_names, goal))
    }
}

pub fn violation_goal(witnesses: &[Witness], probes: &[String]) -> String {
    let holds: Vec<_> = witnesses.iter().map(|w| probes[w.holds].as_str()).collect();
    format!("(assert (not {}))\n", nary("and", "true", &holds))
}
