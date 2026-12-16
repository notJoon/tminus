//! Render a failing obligation using the Go type of each witness.
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Write;
use vcgen::ir::{Program, Type, TypeId};
use z3::ast::{Array, Ast, Dynamic, Int};

pub struct Printer<'a> {
    program: &'a Program,
    model: &'a z3::Model,
    strings: RefCell<HashMap<String, String>>,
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
    pub fn new(program: &'a Program, model: &'a z3::Model, query: &smtenc::SmtQuery) -> Self {
        let by_name: HashMap<_, _> = query
            .string_literals
            .iter()
            .map(|(name, hex)| (name.as_str(), hex))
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
            strings: RefCell::new(literals),
        }
    }

    fn ty(&self, mut id: TypeId) -> &Type {
        loop {
            match &self.program.types[id.0 as usize] {
                Type::Named { underlying, .. } => id = *underlying,
                ty => return ty,
            }
        }
    }

    fn select(&self, array: &Array, index: u64) -> Result<Dynamic, String> {
        self.model
            .eval(&array.select(&Int::from_u64(index)), true)
            .ok_or_else(|| format!("missing model value at index {index}"))
    }

    pub fn slice(&self, id: TypeId, len: u64, ast: &Dynamic) -> Result<String, String> {
        let Type::Slice { elem } = self.ty(id) else {
            return Err("expected slice type in model".into());
        };
        self.sequence(*elem, len, ast)
    }

    fn sequence(&self, elem: TypeId, len: u64, ast: &Dynamic) -> Result<String, String> {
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

    pub fn value(&self, id: TypeId, ast: &Dynamic, internal_tag: bool) -> Result<String, String> {
        Ok(match self.ty(id) {
            Type::Pointer { .. } => match ast.to_string().as_str() {
                "0" => "nil".into(),
                n => format!("non-nil(#{n})"),
            },
            Type::String => {
                let key = ast.to_string();
                let mut strings = self.strings.borrow_mut();
                if let Some(value) = strings.get(&key) {
                    return Ok(value.clone());
                }
                let f = z3::FuncDecl::new("$str_len", &[&ast.get_sort()], &z3::Sort::int());
                let length = if self.model.has_interp(&f) {
                    let Some(n) = self
                        .model
                        .eval(&f.apply(&[ast]), false)
                        .and_then(|v| v.as_int()?.as_u64())
                    else {
                        return Ok(format!("<string {key}>"));
                    };
                    // Leave huge witnesses symbolic to bound output and skip native replay.
                    if n > 4096 {
                        return Ok(format!("<string {key}, length {n}>"));
                    }
                    Some(n)
                } else {
                    None
                };
                for i in 0..=strings.len() {
                    let Some(candidate) = string_candidate(length, i) else {
                        break;
                    };
                    if !strings.values().any(|s| *s == candidate) {
                        strings.insert(key, candidate.clone());
                        return Ok(candidate);
                    }
                }
                format!("<string {key}>")
            }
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

    fn flat_value(&self, id: TypeId, array: &Array, index: &mut u64) -> Result<String, String> {
        match self.ty(id) {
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
