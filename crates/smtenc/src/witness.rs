//! Witness probe deduplication and obligation reachability collection.

use std::collections::{BTreeSet, HashMap};

use indexmap::IndexSet;
use tminus_ir::ir::BindRole;
use tminus_ir::term::{TermId, TermOp};
use tminus_ir::{ContractWitness, ObligationId, WitnessScope};

use crate::encode::{TermEncoder, nary};
use crate::{EncodeError, ProbeId, Witness, WitnessSource, WitnessValue};

/// Deduplicates `(expr, sort)` pairs into 0-based `$witness.N` [`ProbeId`] indices.
#[derive(Default)]
struct Probes(IndexSet<(String, String)>);

impl Probes {
    fn add(&mut self, expr: &str, sort: impl Into<String>) -> ProbeId {
        ProbeId(self.0.insert_full((expr.to_owned(), sort.into())).0)
    }

    fn term(&mut self, enc: &mut TermEncoder<'_>, id: TermId) -> Result<ProbeId, EncodeError> {
        let sort = enc.sort_of(&enc.term_at(id)?.ty)?;
        Ok(self.add(enc.encode_term(id)?, sort))
    }
}

pub(crate) struct BuiltWitnesses {
    pub witnesses: Vec<Witness>,
    pub probes: Vec<String>,
    pub probe_lines: Vec<String>,
    pub goal: String,
}

impl TermEncoder<'_> {
    /// Collects reachable bindings and model values per obligation, returning witnesses,
    /// probe names, probe declaration/assertion lines, and the negated violation goal.
    pub(crate) fn build_witnesses(
        &mut self,
        obligations: &[(ObligationId, String)],
    ) -> Result<BuiltWitnesses, EncodeError> {
        let vc = self.vc;
        let contracts = vc.applied_contracts.values().flatten().fold(
            HashMap::<TermId, Vec<TermId>>::new(),
            |mut map, &ContractWitness { result, predicate }| {
                map.entry(result).or_default().push(predicate);
                map
            },
        );

        let pre_names = self
            .raw_bindings
            .iter()
            .filter(|(_, bind)| matches!(bind.role, BindRole::Pre | BindRole::PreObserve))
            .try_fold(
                HashMap::<TermId, Vec<String>>::new(),
                |mut map, (name, bind)| -> Result<_, EncodeError> {
                    if !matches!(
                        self.term_at(bind.term)?.op,
                        TermOp::Int(_) | TermOp::Bool(_) | TermOp::StringLiteral(_)
                    ) {
                        map.entry(bind.term).or_default().push(name.clone());
                    }
                    Ok(map)
                },
            )?;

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
            let ob = &vc.obligations[id.index()];
            visited.fill(false);
            let (mut models, mut names) = (Vec::new(), BTreeSet::new());
            pending.extend([ob.guard, ob.predicate]);

            while let Some(term) = pending.pop() {
                let node = self.term_at(term)?;
                if std::mem::replace(&mut visited[term.index()], true) {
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
                if let TermOp::Raw(raw_id) = node.op {
                    let raw = vc.raw(raw_id).ok_or_else(|| {
                        EncodeError::InvalidVc(format!("RawId {} out of range", raw_id.0))
                    })?;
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

            let mut values: Vec<_> = names
                .into_iter()
                .filter_map(|name| {
                    let bind = *self.raw_bindings.get(&name)?;
                    Some((|| -> Result<WitnessValue, EncodeError> {
                        let term = self.term_at(bind.term)?;
                        let source = if term.op == TermOp::SliceView
                            && let Some(ty) = bind.ty
                        {
                            let [_, _, _, len, non_nil] = self.fixed_ids(&term.args)?;
                            WitnessSource::Slice {
                                ty,
                                len: probes.term(self, len)?,
                                non_nil: probes.term(self, non_nil)?,
                            }
                        } else {
                            WitnessSource::Binding(bind.ty)
                        };
                        Ok(WitnessValue {
                            source,
                            name,
                            probe: probes.term(self, bind.term)?,
                        })
                    })())
                })
                .collect::<Result<_, _>>()?;
            models.extend_from_slice(&inputs);
            if let Some(indices) = claims.get(&id.index()) {
                models.extend_from_slice(indices);
            }
            models.sort_unstable();
            values.extend(
                models
                    .into_iter()
                    .map(|i| {
                        let v = &vc.model_values[i];
                        let probe = probes.term(self, v.term)?;
                        let guard = probes.add(self.encode_term(v.active)?, "Bool");
                        Ok(WitnessValue {
                            source: WitnessSource::Execution { ty: v.ty, guard },
                            name: model_names[i].clone(),
                            probe,
                        })
                    })
                    .collect::<Result<Vec<_>, EncodeError>>()?,
            );
            witnesses.push(Witness {
                obligation: *id,
                holds: probes.add(expr, "Bool"),
                values,
            });
        }

        let (probe_names, probe_lines): (Vec<_>, Vec<_>) = probes
            .0
            .into_iter()
            .enumerate()
            .map(|(i, (expr, sort))| {
                let name = self.names.fresh(format!("$witness.{i}"));
                let def = format!("(declare-const {name} {sort})\n(assert (= {name} {expr}))");
                (name, def)
            })
            .unzip();
        let goal = violation_goal(&witnesses, &probe_names);
        Ok(BuiltWitnesses {
            witnesses,
            probes: probe_names,
            probe_lines,
            goal,
        })
    }
}

pub(crate) fn violation_goal(witnesses: &[Witness], probes: &[String]) -> String {
    let holds: Vec<_> = witnesses
        .iter()
        .map(|w| probes[w.holds.index()].as_str())
        .collect();
    format!("(assert (not {}))\n", nary("and", "true", &holds))
}
