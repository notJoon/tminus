//! Fingerprint one spec and its reachable lowered declarations. Table indexes
//! are local to a suite, so number references in order of first use.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::HashMap;

#[derive(Default)]
struct References {
    ids: HashMap<usize, usize>,
    pending: Vec<usize>,
}

impl References {
    fn intern(&mut self, value: &mut Value) {
        if let Some(old) = value.as_u64().map(|v| v as usize) {
            let next = self.pending.len();
            let id = self.ids.entry(old).or_insert_with(|| {
                self.pending.push(old);
                next
            });
            *value = json!(*id);
        }
    }
}

struct Projection<'a> {
    ir: &'a Value,
    spec: &'a Value,
    funcs: References,
    types: References,
}

impl Projection<'_> {
    fn type_ids(&mut self, array: &mut Value) {
        if let Some(ids) = array.as_array_mut() {
            for id in ids {
                self.types.intern(id);
            }
        }
    }

    fn normalize(&mut self, node: &mut Value) {
        match node {
            Value::Array(items) => {
                for item in items {
                    self.normalize(item);
                }
            }
            Value::Object(fields) => {
                fields.remove("span");
                fields.remove("spec"); // source attribution in statements and SMT definitions
                if let Some(ty) = fields.get_mut("type") {
                    self.types.intern(ty);
                }
                if let Some(id) = fields.remove("contract").and_then(|c| c.as_u64())
                    && self.spec["contracts"].get(id.to_string()).is_some()
                {
                    fields.insert(
                        "contract".into(),
                        self.ir["contract_targets"][id as usize].clone(),
                    );
                }
                if let Some(callee) = fields.get_mut("callee") {
                    match callee["kind"].as_str() {
                        Some("func") => self.funcs.intern(&mut callee["func"]),
                        Some("iface") => {
                            self.types.intern(&mut callee["iface"]);
                            // Zero denotes abstract interface dispatch.
                            if callee["func"] != 0 {
                                self.funcs.intern(&mut callee["func"]);
                            }
                        }
                        _ => {}
                    }
                }
                for value in fields.values_mut() {
                    self.normalize(value);
                }
            }
            _ => {}
        }
    }

    fn function(&mut self, old: usize) -> Value {
        let source = &self.ir["funcs"][old];
        let opaque = self.spec["harness"].as_u64() != Some(old as u64)
            && ["opaque", "opaque_function"].iter().any(|key| {
                self.spec[*key]
                    .as_array()
                    .is_some_and(|names| names.contains(&source["name"]))
            });
        if opaque {
            // A sibling spec can demand the body of a function abstracted here.
            let mut params: Vec<_> = source["params"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(Value::as_u64)
                .map(|id| source["locals"][id as usize]["type"].clone())
                .collect();
            for ty in &mut params {
                self.types.intern(ty);
            }
            let mut signature = json!({"name":source["name"], "params":params, "results":source["results"],"contract":source["contract"]});
            self.type_ids(&mut signature["results"]);
            self.normalize(&mut signature);
            return signature;
        }
        let mut f = source.clone();
        if let Some(fields) = f.as_object_mut() {
            fields.remove("hash");
        }
        for key in ["values", "results"] {
            if let Some(ids) = f.get_mut(key) {
                self.type_ids(ids);
            }
        }
        self.normalize(&mut f);
        if let Some(fuel) = self.spec["func_loop_fuel"].get(old.to_string()) {
            f["loop_fuel"] = fuel.clone();
        }
        f
    }

    fn ty(&mut self, old: usize) -> Value {
        let mut ty = self.ir["types"][old].clone();
        if let Some(fields) = ty.as_object_mut() {
            for key in ["underlying", "elem", "key"] {
                if let Some(id) = fields.get_mut(key) {
                    self.types.intern(id);
                }
            }
            if let Some(ids) = fields.get_mut("implementors") {
                self.type_ids(ids);
            }
            if fields.get("kind").is_some_and(|k| k == "named") {
                // Executable method targets are edges in lowered call statements.
                fields.remove("methods");
            } else if let Some(methods) = fields.get_mut("methods").and_then(Value::as_array_mut) {
                for method in methods {
                    for key in ["params", "results"] {
                        if let Some(ids) = method.get_mut(key) {
                            self.type_ids(ids);
                        }
                    }
                }
            }
        }
        self.normalize(&mut ty);
        ty
    }
}

pub fn ir_hash(ir: &Value, spec_index: usize) -> Result<String, &'static str> {
    let spec = &ir["specs"][spec_index];
    let mut p = Projection {
        ir,
        spec,
        funcs: References::default(),
        types: References::default(),
    };
    let mut config = spec.clone();
    let fields = config
        .as_object_mut()
        .ok_or("expected lowered spec object")?;
    // Replay metadata only spells the native playback call.
    for key in ["description", "expect", "func_loop_fuel", "replay"] {
        fields.remove(key);
    }
    if let Some(contracts) = fields.get_mut("contracts").and_then(Value::as_object_mut) {
        for (id, predicates) in std::mem::take(contracts) {
            let target =
                &ir["contract_targets"][id.parse::<usize>().map_err(|_| "invalid contract ID")?];
            contracts.insert(
                target.as_str().ok_or("invalid contract target")?.into(),
                predicates,
            );
        }
    }
    let mut init = ir["global_init"].clone();
    p.funcs.intern(&mut init);
    p.funcs.intern(&mut config["harness"]);
    let mut inits = ir["init_funcs"].clone();
    if let Some(ids) = inits.as_array_mut() {
        for id in ids {
            p.funcs.intern(id);
        }
    }
    if let Some(defs) = config.get_mut("smt_defs") {
        p.normalize(defs);
    }
    let mut globals = ir["globals"].clone();
    p.normalize(&mut globals);
    let mut funcs = Vec::new();
    while let Some(&old) = p.funcs.pending.get(funcs.len()) {
        funcs.push(p.function(old));
    }
    let mut types = Vec::new();
    while let Some(&old) = p.types.pending.get(types.len()) {
        types.push(p.ty(old));
    }
    let projection = json!([ir["version"], config, init, inits, globals, funcs, types]);
    let mut hash = Sha256::new();
    serde_json::to_writer(&mut hash, &projection).expect("hash writer is infallible");
    Ok(format!("{:x}", hash.finalize()))
}
