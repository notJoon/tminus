//! Render a failing obligation using the Go type of each witness.
use smtenc::{ProbeId, SmtQuery, WitnessSource};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use tminus_ir::ObligationId;
use tminus_ir::ir::{Program, Type, TypeId};
use z3::ast::{Array, Ast, Dynamic, Int};

struct Printer<'a> {
    program: &'a Program,
    model: &'a z3::Model,
    strings: HashMap<String, String>,
}

fn quote_bytes(bytes: impl IntoIterator<Item = u8>) -> String {
    let mut quoted = String::from("\"");
    for byte in bytes {
        match byte {
            b'"' | b'\\' => {
                quoted.push('\\');
                quoted.push(byte as char);
            }
            32..=126 => quoted.push(byte as char),
            _ => write!(quoted, "\\x{byte:02x}").unwrap(),
        }
    }
    quoted.push('"');
    quoted
}

// Enumerate byte strings of a fixed length, starting with printable ASCII.
fn string_candidate(length: Option<u64>, mut index: usize) -> Option<String> {
    let Some(n) = length else {
        return Some(format!("\"other string {index}\""));
    };
    let candidate = quote_bytes((0..n).map(|_| {
        let byte = b'a'.wrapping_add(index as u8);
        index >>= 8;
        byte
    }));
    (index == 0).then_some(candidate)
}

impl<'a> Printer<'a> {
    fn new(program: &'a Program, model: &'a z3::Model, query: &SmtQuery) -> Self {
        let by_name: HashMap<_, _> = query
            .string_literals
            .iter()
            .map(|lit| (lit.name.as_str(), lit.hex.as_str()))
            .collect();
        let mut literals = HashMap::new();
        for decl in model.iter() {
            if let Some(hex) = by_name.get(decl.name().as_str())
                && let Some(value) = model.get_const_interp(&decl.apply(&[]))
            {
                let bytes = (0..hex.len()).step_by(2).map(|i| {
                    u8::from_str_radix(&hex[i..i + 2], 16).expect("validated string literal")
                });
                literals.insert(value.to_string(), quote_bytes(bytes));
            }
        }
        Self {
            program,
            model,
            strings: literals,
        }
    }

    fn select(&self, array: &Array, index: u64) -> Result<Dynamic, String> {
        self.model
            .eval(&array.select(&Int::from_u64(index)), true)
            .ok_or_else(|| format!("missing model value at index {index}"))
    }

    fn slice(&mut self, id: TypeId, len: u64, ast: &Dynamic) -> Result<String, String> {
        let Type::Slice { elem } = self.program.underlying(id).map_err(|e| e.to_string())? else {
            return Err("expected slice type in model".into());
        };
        self.sequence(*elem, len, ast)
    }

    fn sequence(&mut self, elem: TypeId, len: u64, ast: &Dynamic) -> Result<String, String> {
        let array = ast.as_array().ok_or("expected array in model")?;
        let mut values = Vec::new();
        for i in 0..len.min(32) {
            values.push(self.value(elem, &self.select(&array, i)?, false)?);
        }
        if len > 32 {
            values.push("...".into());
        }
        Ok(format!("[{}]", values.join(", ")))
    }

    fn value(&mut self, id: TypeId, ast: &Dynamic, internal_tag: bool) -> Result<String, String> {
        let ty = self.program.underlying(id).map_err(|e| e.to_string())?;
        Ok(match ty {
            Type::Pointer { .. } => match ast.to_string().as_str() {
                "0" => "nil".into(),
                n => format!("non-nil(#{n})"),
            },
            Type::String => self.string(ast),
            Type::Array { len, elem } => self.sequence(*elem, *len, ast)?,
            Type::Struct { .. } => self.flat_value(
                id,
                &ast.as_array().ok_or("expected struct snapshot")?,
                &mut 0,
            )?,
            Type::Interface {
                open, implementors, ..
            } => {
                let tag = ast.as_int().and_then(|i| i.as_u64());
                if tag == Some(0) {
                    return Ok("nil".into());
                }
                let concrete = tag.and_then(|n| usize::try_from(n - 1).ok()).and_then(|i| {
                    if internal_tag || *open {
                        (i < self.program.types.len()).then_some(TypeId(i as u32))
                    } else {
                        implementors.get(i).copied()
                    }
                });
                match concrete.and_then(|id| self.program.type_labels.get(&id)) {
                    Some(name) => format!("{name}(…)"),
                    None => format!("<dynamic type {ast}>"),
                }
            }
            _ => {
                let raw = ast.to_string();
                raw.strip_prefix("(- ")
                    .and_then(|s| s.strip_suffix(')'))
                    .map(|n| format!("-{n}"))
                    .unwrap_or(raw)
            }
        })
    }

    fn string(&mut self, ast: &Dynamic) -> String {
        if let Some(seq) = ast.as_seq() {
            let Some(n) = self
                .model
                .eval(&seq.length(), true)
                .and_then(|v| v.as_u64())
            else {
                return "<symbolic string>".into();
            };
            if n > 4096 {
                return format!("<string length {n}>");
            }
            let mut bytes = Vec::with_capacity(n as usize);
            for i in 0..n {
                let Some(b) = self
                    .model
                    .eval(&seq.nth(Int::from_u64(i)), true)
                    .and_then(|v| v.as_bv()?.as_u64())
                else {
                    return "<symbolic string>".into();
                };
                bytes.push(b as u8);
            }
            return quote_bytes(bytes);
        }
        let key = ast.to_string();
        let strings = &mut self.strings;
        if let Some(value) = strings.get(&key) {
            return value.clone();
        }
        let f = z3::FuncDecl::new(smtenc::STRING_LEN, &[&ast.get_sort()], &z3::Sort::int());
        // Unmeasured strings can inherit a negative or already occupied zero default.
        let length = self
            .model
            .has_interp(&f)
            .then(|| self.model.eval(&f.apply(&[ast]), false))
            .flatten()
            .and_then(|v| v.as_int()?.as_u64())
            .filter(|&n| n != 0 || !strings.values().any(|s| s == "\"\""));
        if let Some(n) = length
            && n > 4096
        {
            return format!("<string {key}, length {n}>");
        }
        let candidate = (0..=strings.len())
            .map_while(|i| string_candidate(length, i))
            .find(|s| !strings.values().any(|used| used == s));
        let Some(candidate) = candidate else {
            return format!("<string {key}>");
        };
        strings.insert(key, candidate.clone());
        candidate
    }

    fn flat_value(&mut self, id: TypeId, array: &Array, index: &mut u64) -> Result<String, String> {
        match self.program.underlying(id).map_err(|e| e.to_string())? {
            Type::Struct { fields } => {
                let mut values = Vec::new();
                for field in fields {
                    values.push(format!(
                        "{}: {}",
                        field.name,
                        self.flat_value(field.ty, array, index)?
                    ));
                }
                Ok(format!("{{{}}}", values.join(", ")))
            }
            Type::Array { elem, len } => {
                let mut values = Vec::new();
                for _ in 0..(*len).min(32) {
                    values.push(self.flat_value(*elem, array, index)?);
                }
                if *len > 32 {
                    // Struct snapshots flatten each supported array element into one scalar.
                    *index += len - 32;
                    values.push("...".into());
                }
                Ok(format!("[{}]", values.join(", ")))
            }
            ty => {
                let leaf = self.select(array, *index)?;
                *index += 1;
                if matches!(ty, Type::Bool) {
                    Ok((leaf.to_string() == "1").to_string())
                } else {
                    self.value(id, &leaf, false)
                }
            }
        }
    }
}

pub(super) fn extract_witnesses(
    query: &SmtQuery,
    model: &z3::Model,
    program: Option<&Program>,
) -> Result<BTreeMap<ObligationId, BTreeMap<String, String>>, String> {
    let mut models = BTreeMap::new();
    let declarations: BTreeMap<_, _> = model
        .iter()
        .filter(|d| d.arity() == 0)
        .map(|d| (d.name(), d))
        .collect();
    let eval = |id: ProbeId| {
        let name = query
            .probe(id)
            .ok_or_else(|| format!("spec {}: unknown probe {id}", query.spec))?;
        declarations
            .get(name)
            .and_then(|d| model.get_const_interp(&d.apply(&[])))
            .ok_or_else(|| format!("spec {}: missing model declaration {name}", query.spec))
    };
    let boolean = |id: ProbeId| {
        eval(id)?
            .as_bool()
            .and_then(|b| b.as_bool())
            .ok_or_else(|| {
                format!(
                    "spec {}: model did not determine an obligation or call guard",
                    query.spec
                )
            })
    };
    let mut printer = program.map(|p| Printer::new(p, model, query));
    for w in &query.witnesses {
        if boolean(w.holds)? {
            continue;
        }
        let mut values = BTreeMap::new();
        for value in &w.values {
            if let WitnessSource::Execution { guard, .. } = value.source
                && !boolean(guard)?
            {
                continue;
            }
            let ast = eval(value.probe)?;
            let rendered = match (&mut printer, value.source) {
                (Some(printer), WitnessSource::Slice { ty, len, non_nil }) => {
                    if boolean(non_nil)? {
                        let len = eval(len)?
                            .as_int()
                            .and_then(|i| i.as_u64())
                            .ok_or("invalid model slice length")?;
                        printer.slice(ty, len, &ast)?
                    } else {
                        "nil".into()
                    }
                }
                (Some(printer), WitnessSource::Binding(Some(ty))) => {
                    printer.value(ty, &ast, false)?
                }
                (Some(printer), WitnessSource::Execution { ty, .. }) => {
                    printer.value(ty, &ast, true)?
                }
                _ => ast.to_string(),
            };
            values.insert(value.name.clone(), rendered);
        }
        if printer.is_some() {
            join_interface_payloads(&mut values, &w.values);
        }
        models.insert(w.obligation, values);
    }
    if models.is_empty() {
        return Err(format!(
            "spec {}: sat model has no failing obligation",
            query.spec
        ));
    }
    Ok(models)
}

fn join_interface_payloads(
    values: &mut BTreeMap<String, String>,
    witnesses: &[smtenc::WitnessValue],
) {
    for witness in witnesses {
        let Some((name, call)) = witness.name.split_once(" (type tag)") else {
            continue;
        };
        let key = format!("{name}{call}");
        let payload_key = format!("{name} (payload){call}");
        if let Some(mut rendered) = values.remove(&witness.name) {
            if rendered.ends_with("(…)")
                && let Some(payload) = values.remove(&payload_key)
            {
                rendered = rendered.replace("(…)", &format!("({payload})"));
            }
            values.insert(key, rendered);
        }
    }
}
