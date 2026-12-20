//! Render a failing obligation using the Go type of each witness.
use super::{Found, ReplayModel};
use smtenc::{ProbeId, SmtQuery, Witness, WitnessSource, WitnessValue};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tminus_ir::ir::{Program, Type, TypeId};
use tminus_ir::{ReplayScalar, ReplayShape, ReplaySlice, ReplayValue};
use z3::ast::{Array, Ast, Dynamic, Int, Seq};

const MAX_STRING_BYTES: u64 = 4096;

/// Elements one playback may materialize across all inputs, checked before reading them.
pub const MAX_REPLAY_ELEMENTS: u64 = 1 << 16;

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

fn format_scalar(raw: String) -> String {
    raw.strip_prefix("(- ")
        .and_then(|s| s.strip_suffix(')'))
        .map(|n| format!("-{n}"))
        .unwrap_or(raw)
}

// Bound nested names even for recursive types in hand-written IR.
fn short_type(program: &Program, id: TypeId, depth: usize) -> String {
    if let Some(label) = program.type_labels.get(&id) {
        return label.clone();
    }
    let child = |id| {
        if depth == 0 {
            "…".into()
        } else {
            short_type(program, id, depth - 1)
        }
    };
    match program.types.get(id.index()) {
        Some(Type::Named { name, .. } | Type::External { name }) => name.clone(),
        Some(Type::Pointer { elem, .. }) => format!("*{}", child(*elem)),
        Some(Type::Array { len, elem }) => format!("[{len}]{}", child(*elem)),
        Some(Type::Slice { elem }) => format!("[]{}", child(*elem)),
        Some(Type::Map { key, elem }) => format!("map[{}]{}", child(*key), child(*elem)),
        Some(Type::Struct { fields }) => {
            let mut names: Vec<_> = fields.iter().take(3).map(|f| f.name.as_str()).collect();
            if fields.len() > names.len() {
                names.push("…");
            }
            format!("struct{{{}}}", names.join(", "))
        }
        Some(Type::Int { bits, signed }) => format!("{}int{bits}", if *signed { "" } else { "u" }),
        Some(Type::Interface { .. }) => "interface{…}".into(),
        Some(Type::Bool) => "bool".into(),
        Some(Type::String) => "string".into(),
        None => "…".into(),
    }
}

fn format_interface(
    program: &Program,
    ast: &Dynamic,
    implementors: &[TypeId],
    uses_program_tag: bool,
) -> String {
    let tag = ast.as_int().and_then(|i| i.as_u64());
    if tag == Some(0) {
        return "nil".into();
    }
    let index = tag.and_then(|n| usize::try_from(n - 1).ok());
    let concrete = index.and_then(|i| {
        if uses_program_tag {
            (i < program.types.len()).then_some(TypeId(i as u32))
        } else {
            implementors.get(i).copied()
        }
    });
    match concrete.filter(|id| id.index() < program.types.len()) {
        Some(id) => format!("{}(…)", short_type(program, id, 4)),
        None => format!("<dynamic type {ast}>"),
    }
}

fn format_byte_sequence(model: &z3::Model, seq: &Seq) -> Option<String> {
    let len = model.eval(&seq.length(), true)?.as_u64()?;
    if len > MAX_STRING_BYTES {
        return Some(format!("<string length {len}>"));
    }
    let mut bytes = Vec::with_capacity(len as usize);
    for i in 0..len {
        let byte = model
            .eval(&seq.nth(Int::from_u64(i)), true)?
            .as_bv()?
            .as_u64()?;
        bytes.push(byte as u8);
    }
    Some(quote_bytes(bytes))
}

fn modeled_string_length(model: &z3::Model, ast: &Dynamic) -> Option<u64> {
    let length = z3::FuncDecl::new(smtenc::STRING_LEN, &[&ast.get_sort()], &z3::Sort::int());
    if !model.has_interp(&length) {
        return None;
    }
    model.eval(&length.apply(&[ast]), false)?.as_int()?.as_u64()
}

/// Model value of each string literal constant, mapped to its Go bytes.
fn string_literals(model: &z3::Model, query: &SmtQuery) -> HashMap<String, Vec<u8>> {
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
            let bytes = (0..hex.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).expect("validated string literal"))
                .collect();
            literals.insert(value.to_string(), bytes);
        }
    }
    literals
}

impl<'a> Printer<'a> {
    fn new(program: &'a Program, model: &'a z3::Model, query: &SmtQuery) -> Self {
        Self {
            program,
            model,
            strings: string_literals(model, query)
                .into_iter()
                .map(|(value, bytes)| (value, quote_bytes(bytes)))
                .collect(),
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
        match ty {
            Type::Pointer { .. } => Ok(match ast.to_string().as_str() {
                "0" => "nil".into(),
                n => format!("non-nil(#{n})"),
            }),
            Type::String => Ok(self.string(ast)),
            Type::Array { len, elem } => self.sequence(*elem, *len, ast),
            Type::Struct { .. } => {
                let array = ast.as_array().ok_or("expected struct snapshot")?;
                self.flat_value(id, &array, &mut 0)
            }
            Type::Interface {
                open, implementors, ..
            } => Ok(format_interface(
                self.program,
                ast,
                implementors,
                internal_tag || *open,
            )),
            _ => Ok(format_scalar(ast.to_string())),
        }
    }

    fn string(&mut self, ast: &Dynamic) -> String {
        match ast.as_seq() {
            Some(seq) => {
                format_byte_sequence(self.model, &seq).unwrap_or_else(|| "<symbolic string>".into())
            }
            None => self.uninterpreted_string(ast),
        }
    }

    fn uninterpreted_string(&mut self, ast: &Dynamic) -> String {
        let key = ast.to_string();
        if let Some(value) = self.strings.get(&key) {
            return value.clone();
        }
        // An unmeasured string can inherit zero even when another value represents "".
        let length = modeled_string_length(self.model, ast)
            .filter(|&n| n != 0 || !self.strings.values().any(|s| s == "\"\""));
        if let Some(n) = length
            && n > MAX_STRING_BYTES
        {
            return format!("<string {key}, length {n}>");
        }
        let candidate = (0..=self.strings.len())
            .map_while(|i| string_candidate(length, i))
            .find(|s| !self.strings.values().any(|used| used == s));
        let Some(candidate) = candidate else {
            return format!("<string {key}>");
        };
        self.strings.insert(key, candidate.clone());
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

struct ModelProbes<'a> {
    query: &'a SmtQuery,
    model: &'a z3::Model,
    declarations: BTreeMap<String, z3::FuncDecl>,
}

impl<'a> ModelProbes<'a> {
    fn new(query: &'a SmtQuery, model: &'a z3::Model) -> Self {
        let declarations = model
            .iter()
            .filter(|decl| decl.arity() == 0)
            .map(|decl| (decl.name(), decl))
            .collect();
        Self {
            query,
            model,
            declarations,
        }
    }

    fn value(&self, id: ProbeId) -> Result<Dynamic, String> {
        let spec = &self.query.spec;
        let name = self
            .query
            .probe(id)
            .ok_or_else(|| format!("spec {spec}: unknown probe {id}"))?;
        self.declarations
            .get(name)
            .and_then(|decl| self.model.get_const_interp(&decl.apply(&[])))
            .ok_or_else(|| format!("spec {spec}: missing model declaration {name}"))
    }

    fn boolean(&self, id: ProbeId) -> Result<bool, String> {
        self.value(id)?
            .as_bool()
            .and_then(|b| b.as_bool())
            .ok_or_else(|| {
                format!(
                    "spec {}: model did not determine an obligation or call guard",
                    self.query.spec
                )
            })
    }
}

fn render_witness_value(
    value: &WitnessValue,
    probes: &ModelProbes<'_>,
    printer: Option<&mut Printer<'_>>,
) -> Result<Option<String>, String> {
    match value.source {
        WitnessSource::Execution { guard, .. }
        | WitnessSource::Slice {
            guard: Some(guard), ..
        } if !probes.boolean(guard)? => return Ok(None),
        _ => {}
    }
    let ast = probes.value(value.probe)?;
    let rendered = match (printer, value.source) {
        (
            Some(printer),
            WitnessSource::Slice {
                ty, len, non_nil, ..
            },
        ) => {
            if probes.boolean(non_nil)? {
                let len = probes
                    .value(len)?
                    .as_int()
                    .and_then(|i| i.as_u64())
                    .ok_or("invalid model slice length")?;
                printer.slice(ty, len, &ast)?
            } else {
                "nil".into()
            }
        }
        (Some(printer), WitnessSource::Binding(Some(ty))) => printer.value(ty, &ast, false)?,
        (Some(printer), WitnessSource::Execution { ty, .. }) => printer.value(ty, &ast, true)?,
        (None, _) | (_, WitnessSource::Binding(None)) => ast.to_string(),
    };
    Ok(Some(rendered))
}

fn witness_values(
    witness: &Witness,
    probes: &ModelProbes<'_>,
    mut printer: Option<&mut Printer<'_>>,
) -> Result<BTreeMap<String, String>, String> {
    let mut values = BTreeMap::new();
    for value in &witness.values {
        if let Some(rendered) = render_witness_value(value, probes, printer.as_deref_mut())? {
            values.insert(value.name.clone(), rendered);
        }
    }
    if printer.is_some() {
        join_interface_payloads(&mut values, &witness.values);
    }
    Ok(values)
}

pub(super) fn extract_witnesses<'a>(
    query: &SmtQuery,
    witnesses: impl Iterator<Item = &'a Witness>,
    model: &z3::Model,
    program: Option<&Program>,
    remaining: Duration,
) -> Result<Found, String> {
    let start = Instant::now();
    let probes = ModelProbes::new(query, model);
    let mut printer = program.map(|p| Printer::new(p, model, query));
    let mut found = Found::default();
    for witness in witnesses {
        if !probes.boolean(witness.holds)? {
            let values = witness_values(witness, &probes, printer.as_mut())?;
            found.models.insert(witness.obligation, values);
        }
    }
    if found.models.is_empty() {
        return Err(format!(
            "spec {}: sat model has no failing obligation",
            query.spec
        ));
    }
    if !query.replay.is_empty() {
        let now = Instant::now();
        let deadline = now + remaining.saturating_sub(now - start) / 4;
        let replay = Arc::new(replay_inputs(query, &probes, model, deadline));
        for &id in found.models.keys() {
            found.replay.insert(id, Arc::clone(&replay));
        }
    }
    Ok(found)
}

/// Reads every replay input from one model. Failures stay local to playback.
fn replay_inputs(
    query: &SmtQuery,
    probes: &ModelProbes<'_>,
    model: &z3::Model,
    deadline: Instant,
) -> ReplayModel {
    check_deadline(deadline)?;
    let mut replayer = Replayer {
        probes,
        model,
        literals: string_literals(model, query),
        budget: MAX_REPLAY_ELEMENTS,
        deadline,
    };
    query
        .replay
        .iter()
        .map(|input| {
            check_deadline(deadline)?;
            let value = input
                .value
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|shape| replayer.value(shape));
            check_deadline(deadline)?;
            value
                .map(|value| (input.name.clone(), value))
                .map_err(|err| format!("input {}: {err}", input.name))
        })
        .collect()
}

fn check_deadline(deadline: Instant) -> Result<(), String> {
    if Instant::now() >= deadline {
        return Err("replay extraction stopped to stay within the verification budget".into());
    }
    Ok(())
}

struct Replayer<'a> {
    probes: &'a ModelProbes<'a>,
    model: &'a z3::Model,
    literals: HashMap<String, Vec<u8>>,
    budget: u64,
    deadline: Instant,
}

impl Replayer<'_> {
    fn value(&mut self, shape: &ReplayShape<ProbeId>) -> Result<ReplayValue, String> {
        check_deadline(self.deadline)?;
        Ok(match shape {
            ReplayShape::Scalar(kind, probe) => {
                let ast = self.probes.value(*probe)?;
                self.scalar(*kind, &ast)?
            }
            ReplayShape::Array { elem, len, term } => {
                let ast = self.probes.value(*term)?;
                ReplayValue::Array(self.elements(*elem, &ast, *len)?)
            }
            ReplayShape::Struct(fields) => ReplayValue::Struct(
                fields
                    .iter()
                    .map(|field| self.value(field))
                    .collect::<Result<_, _>>()?,
            ),
            ReplayShape::Pointer { id, pointee } => match self.count(*id)? {
                0 => ReplayValue::Pointer(None),
                id => ReplayValue::Pointer(Some((id, Box::new(self.value(pointee)?)))),
            },
            ReplayShape::Slice {
                elem,
                offset,
                len,
                cap,
                backings,
            } => {
                let mut selected = None;
                for (i, backing) in (0u64..).zip(backings) {
                    self.check_progress(i)?;
                    if self.probes.boolean(backing.selected)? {
                        selected = Some(backing);
                        break;
                    }
                }
                let Some(backing) = selected else {
                    return Ok(ReplayValue::Slice(None));
                };
                let (offset, len, cap) =
                    (self.count(*offset)?, self.count(*len)?, self.count(*cap)?);
                if len > cap {
                    return Err("slice length exceeds capacity".into());
                }
                let extent = offset
                    .checked_add(cap)
                    .ok_or("slice window exceeds the address space")?;
                let ast = self.probes.value(backing.contents)?;
                ReplayValue::Slice(Some(ReplaySlice {
                    object: backing.object,
                    offset,
                    len,
                    cap,
                    contents: self.elements(*elem, &ast, extent)?,
                }))
            }
        })
    }

    fn count(&self, probe: ProbeId) -> Result<u64, String> {
        let ast = self.probes.value(probe)?;
        ast.as_int()
            .and_then(|n| n.as_u64())
            .ok_or_else(|| format!("expected a nonnegative integer in the model, got {ast}"))
    }

    fn check_progress(&self, index: u64) -> Result<(), String> {
        if index.is_multiple_of(256) {
            check_deadline(self.deadline)?;
        }
        Ok(())
    }

    fn reserve(&mut self, n: u64) -> Result<(), String> {
        self.budget = self.budget.checked_sub(n).ok_or_else(|| {
            format!("needs more than {MAX_REPLAY_ELEMENTS} materialized elements")
        })?;
        Ok(())
    }

    fn elements(
        &mut self,
        elem: ReplayScalar,
        ast: &Dynamic,
        len: u64,
    ) -> Result<Vec<ReplayValue>, String> {
        self.reserve(len)?;
        let array = ast.as_array().ok_or("expected an array in the model")?;
        (0..len)
            .map(|i| {
                self.check_progress(i)?;
                let value = self
                    .model
                    .eval(&array.select(&Int::from_u64(i)), true)
                    .ok_or_else(|| format!("missing model value at index {i}"))?;
                self.scalar(elem, &value)
            })
            .collect()
    }

    fn scalar(&mut self, kind: ReplayScalar, ast: &Dynamic) -> Result<ReplayValue, String> {
        match kind {
            ReplayScalar::Bool => ast
                .as_bool()
                .and_then(|b| b.as_bool())
                .map(ReplayValue::Bool)
                .ok_or_else(|| format!("expected a Boolean in the model, got {ast}")),
            ReplayScalar::Int => {
                let text = format_scalar(ast.to_string());
                let digits = text.strip_prefix('-').unwrap_or(&text);
                if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
                    return Err(format!("expected an integer in the model, got {ast}"));
                }
                Ok(ReplayValue::Int(text))
            }
            ReplayScalar::String => self.string(ast).map(ReplayValue::Bytes),
        }
    }

    fn string(&mut self, ast: &Dynamic) -> Result<Vec<u8>, String> {
        if let Some(seq) = ast.as_seq() {
            let len = self
                .model
                .eval(&seq.length(), true)
                .and_then(|n| n.as_u64())
                .ok_or("symbolic string length")?;
            self.reserve(len)?;
            return (0..len)
                .map(|i| {
                    self.check_progress(i)?;
                    self.model
                        .eval(&seq.nth(Int::from_u64(i)), true)
                        .and_then(|b| b.as_bv())
                        .and_then(|b| b.as_u64())
                        .map(|b| b as u8)
                        .ok_or_else(|| "symbolic string byte".to_owned())
                })
                .collect();
        }
        let key = ast.to_string();
        if let Some(bytes) = self.literals.get(&key) {
            self.reserve(bytes.len() as u64)?;
            return Ok(self.literals[&key].clone());
        }
        // Zero length determines the value only when no other value already represents "".
        if modeled_string_length(self.model, ast) == Some(0)
            && !self.literals.values().any(Vec::is_empty)
        {
            return Ok(Vec::new());
        }
        Err("symbolic string".into())
    }
}

fn join_interface_payloads(values: &mut BTreeMap<String, String>, witnesses: &[WitnessValue]) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use tminus_ir::ir::Field;

    #[test]
    fn names_unlabelled_interface_implementors() {
        let mut program = tminus_ir::parse_program(include_bytes!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap()
        .into_inner();
        program.type_labels.clear();
        program.types = vec![
            Type::External {
                name: "pkg.Handle".into(),
            },
            Type::Struct {
                fields: ["A", "B", "C", "D"]
                    .map(|name| Field {
                        name: name.into(),
                        ty: TypeId(0),
                    })
                    .into(),
            },
            Type::Pointer {
                elem: TypeId(1),
                zero_size: false,
            },
        ];
        let implementors = [TypeId(2), TypeId(0)];
        let render = |tag, program_tag| {
            format_interface(
                &program,
                &Int::from_u64(tag).into(),
                &implementors,
                program_tag,
            )
        };
        assert_eq!(render(1, false), "*struct{A, B, C, …}(…)");
        assert_eq!(render(1, true), "pkg.Handle(…)");
        assert_eq!(render(0, true), "nil");
        assert_eq!(render(3, false), "<dynamic type 3>");
        assert_eq!(render(4, true), "<dynamic type 4>");
    }
}
