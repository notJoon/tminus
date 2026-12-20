//! Witness probe deduplication and obligation reachability collection.

use std::collections::{BTreeSet, HashMap};

use indexmap::IndexSet;
use tminus_ir::ir::BindRole;
use tminus_ir::term::{TermId, TermOp};
use tminus_ir::{ContractWitness, ObligationId, ReplayInput, WitnessScope};

use crate::decls::{NameGen, nary};
use crate::encode::{RawBinding, TermEncoder};
use crate::{EncodeError, ProbeId, Witness, WitnessSource, WitnessValue};

/// Deduplicates `(expr, sort)` pairs into 0-based `$witness.N` [`ProbeId`] indices.
#[derive(Default)]
struct Probes(IndexSet<(String, String)>);

impl Probes {
    fn add(&mut self, expr: &str, sort: impl Into<String>) -> ProbeId {
        ProbeId(self.0.insert_full((expr.to_owned(), sort.into())).0)
    }

    fn term(&mut self, enc: &mut TermEncoder<'_>, id: TermId) -> Result<ProbeId, EncodeError> {
        let sort = enc.decls.sort_of(&enc.term_at(id)?.ty)?;
        Ok(self.add(enc.encode_term(id)?, sort))
    }

    fn emit(self, names: &mut NameGen) -> (Vec<String>, Vec<String>) {
        self.0
            .into_iter()
            .enumerate()
            .map(|(i, (expr, sort))| {
                let name = names.fresh(format!("$witness.{i}"));
                let def = format!("(declare-const {name} {sort})\n(assert (= {name} {expr}))");
                (name, def)
            })
            .unzip()
    }
}

/// Precomputed lookup tables for witness reachability across obligations.
struct WitnessIndex {
    contracts: HashMap<TermId, Vec<TermId>>,
    pre_names: HashMap<TermId, Vec<String>>,
    model_names: Vec<String>,
    model_indices: HashMap<TermId, Vec<usize>>,
    inputs: Vec<usize>,
    claims: HashMap<usize, Vec<usize>>,
}

impl WitnessIndex {
    fn build(enc: &TermEncoder<'_>) -> Result<Self, EncodeError> {
        let vc = enc.vc;
        let mut contracts = HashMap::<TermId, Vec<TermId>>::new();
        for &ContractWitness { result, predicate } in vc.applied_contracts.values().flatten() {
            contracts.entry(result).or_default().push(predicate);
        }
        let mut pre_names = HashMap::<TermId, Vec<String>>::new();
        for (name, bind) in &enc.raw_bindings {
            if matches!(bind.role, BindRole::Pre | BindRole::PreObserve)
                && !matches!(
                    enc.term_at(bind.term)?.op,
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
            let display_name = match v.scope {
                WitnessScope::Input => {
                    inputs.push(i);
                    v.name.clone()
                }
                WitnessScope::Claim(index) => {
                    claims.entry(index).or_default().push(i);
                    v.name.clone()
                }
                WitnessScope::Reachable => {
                    model_indices.entry(v.term).or_default().push(i);
                    let n = counts.entry(&v.name).or_default();
                    *n += 1;
                    match *n {
                        1 => v.name.clone(),
                        n => format!("{} (call {n})", v.name),
                    }
                }
            };
            model_names.push(display_name);
        }

        Ok(Self {
            contracts,
            pre_names,
            model_names,
            model_indices,
            inputs,
            claims,
        })
    }

    fn collect_reachable(
        &self,
        enc: &TermEncoder<'_>,
        id: ObligationId,
        visited: &mut [bool],
    ) -> Result<(BTreeSet<String>, Vec<usize>), EncodeError> {
        let vc = enc.vc;
        let ob = &vc.obligations[id.index()];
        let mut pending = Vec::new();
        // Inputs and claim values are included independently of term reachability.
        if !vc.raws.is_empty() || !self.model_indices.is_empty() || !self.contracts.is_empty() {
            visited.fill(false);
            pending.extend([ob.guard, ob.predicate]);
        }
        let mut names = BTreeSet::new();
        let mut models = Vec::new();

        while let Some(term) = pending.pop() {
            let node = enc.term_at(term)?;
            if std::mem::replace(&mut visited[term.index()], true) {
                continue;
            }
            if let Some(pre) = self.pre_names.get(&term) {
                names.extend(pre.iter().cloned());
            }
            if let Some(indices) = self.model_indices.get(&term) {
                models.extend_from_slice(indices);
            }
            if let Some(extra) = self.contracts.get(&term) {
                pending.extend(extra);
            }
            let TermOp::Raw(raw_id) = node.op else {
                pending.extend(&node.args);
                continue;
            };
            let raw = vc.raw(raw_id).ok_or_else(|| {
                EncodeError::InvalidVc(format!("RawId {} out of range", raw_id.0))
            })?;
            for (bind, &arg) in raw
                .binds
                .iter()
                .zip(&node.args)
                .filter(|(bind, _)| bind.referenced)
            {
                pending.push(arg);
                if !matches!(
                    bind.role,
                    BindRole::Argument | BindRole::Result | BindRole::Literal
                ) {
                    names.insert(bind.name.clone());
                }
            }
        }

        models.extend_from_slice(&self.inputs);
        if let Some(indices) = self.claims.get(&id.index()) {
            models.extend_from_slice(indices);
        }
        models.sort_unstable();
        Ok((names, models))
    }
}

pub(crate) struct BuiltWitnesses {
    pub witnesses: Vec<Witness>,
    pub replay: Option<Result<Vec<ReplayInput<ProbeId>>, String>>,
    pub probes: Vec<String>,
    pub probe_lines: Vec<String>,
    pub goal: String,
}

impl TermEncoder<'_> {
    fn binding_witness(
        &mut self,
        probes: &mut Probes,
        name: String,
        bind: RawBinding,
    ) -> Result<WitnessValue, EncodeError> {
        let term = self.term_at(bind.term)?;
        let source = match bind.ty {
            Some(ty) if term.op == TermOp::SliceView => {
                let [_, _, _, len, non_nil] = self.fixed_ids(&term.args)?;
                WitnessSource::Slice {
                    ty,
                    len: probes.term(self, len)?,
                    non_nil: probes.term(self, non_nil)?,
                    guard: None,
                }
            }
            ty => WitnessSource::Binding(ty),
        };
        Ok(WitnessValue {
            source,
            name,
            probe: probes.term(self, bind.term)?,
        })
    }

    fn execution_witness(
        &mut self,
        probes: &mut Probes,
        index: usize,
        name: &str,
    ) -> Result<WitnessValue, EncodeError> {
        let v = &self.vc.model_values[index];
        let probe = probes.term(self, v.term)?;
        let guard = probes.add(self.encode_term(v.active)?, "Bool");
        let term = self.term_at(v.term)?;
        let source = if term.op == TermOp::SliceView {
            let [_, _, _, len, non_nil] = self.fixed_ids(&term.args)?;
            WitnessSource::Slice {
                ty: v.ty,
                len: probes.term(self, len)?,
                non_nil: probes.term(self, non_nil)?,
                guard: Some(guard),
            }
        } else {
            WitnessSource::Execution { ty: v.ty, guard }
        };
        Ok(WitnessValue {
            source,
            name: name.to_owned(),
            probe,
        })
    }

    fn build_obligation_witness(
        &mut self,
        index: &WitnessIndex,
        probes: &mut Probes,
        id: ObligationId,
        expr: &str,
        visited: &mut [bool],
    ) -> Result<Witness, EncodeError> {
        let (names, models) = index.collect_reachable(self, id, visited)?;
        let mut values: Vec<_> = names
            .into_iter()
            .filter_map(|name| {
                let bind = *self.raw_bindings.get(&name)?;
                Some(self.binding_witness(probes, name, bind))
            })
            .collect::<Result<_, _>>()?;
        for i in models {
            values.push(self.execution_witness(probes, i, &index.model_names[i])?);
        }
        Ok(Witness {
            unsupported: self.vc.obligations[id.index()].kind.is_unsupported(),
            obligation: id,
            holds: probes.add(expr, "Bool"),
            values,
        })
    }

    /// Collects reachable bindings and model values per obligation, returning witnesses,
    /// probe names, probe declaration/assertion lines, and the negated violation goal.
    pub(crate) fn build_witnesses(
        &mut self,
        obligations: &[(ObligationId, String)],
    ) -> Result<BuiltWitnesses, EncodeError> {
        let index = WitnessIndex::build(self)?;
        let mut probes = Probes::default();
        let mut visited = vec![false; self.vc.terms.len()];
        let witnesses: Vec<Witness> = obligations
            .iter()
            .map(|(id, expr)| {
                self.build_obligation_witness(&index, &mut probes, *id, expr, &mut visited)
            })
            .collect::<Result<_, _>>()?;
        let replay = self.vc.replay.as_ref().map(|replay| {
            let inputs = replay.inputs.as_ref().map_err(Clone::clone)?;
            inputs
                .iter()
                .map(|input| {
                    Ok(ReplayInput {
                        name: input.name.clone(),
                        ty: input.ty,
                        value: input
                            .value
                            .try_map(&mut |&id| probes.term(self, id))
                            .map_err(|err| format!("input {}: {err}", input.name))?,
                    })
                })
                .collect()
        });
        let (probes, probe_lines) = probes.emit(&mut self.names);
        let goal = violation_goal(witnesses.iter(), &probes);
        Ok(BuiltWitnesses {
            witnesses,
            replay,
            probes,
            probe_lines,
            goal,
        })
    }
}

/// Builds the assertion that at least one selected witness fails.
/// Each witness must reference a holds probe in `probes`.
pub fn violation_goal<'a>(
    witnesses: impl Iterator<Item = &'a Witness>,
    probes: &[String],
) -> String {
    let holds: Vec<_> = witnesses
        .map(|w| probes[w.holds.index()].as_str())
        .collect();
    format!("(assert (not {}))\n", nary("and", "true", &holds))
}
