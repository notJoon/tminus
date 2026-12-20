//! Go statements that rebuild a scan counterexample's inputs for native playback.

use std::collections::{BTreeMap, HashMap, HashSet};

use serde::{Deserialize, Serialize};
use tminus_ir::ir::{CalleeKind, Func, LocalDecl, Program, ScanReplay, Stmt, Type, TypeId};
use tminus_ir::{ReplayObject, ReplaySlice, ReplayValue};

/// Native call setup for one scan counterexample. Setup runs before the recovered call.
#[derive(Debug, Serialize, Deserialize)]
pub struct ScanTest {
    pub package: String,
    pub imports: Vec<(String, String)>,
    pub setup: Vec<String>,
    pub call: String,
    pub helpers: Vec<String>,
}

const ALLOC: &str = "func tminusAlloc[P ~*E, E any](p *P) { *p = P(new(E)) }";
const SHARE: &str = "func tminusShare[P ~*E, Q ~*E, E any](dst *P, src Q) { *dst = P(src) }";
const MAKE: &str = "func tminusMakeLike[S ~[]E, E any](_ S, n int) S { return make(S, n) }";
const WINDOW: &str = "func tminusWindow[S ~[]E, B ~[]E, E any](dst *S, back B, lo, hi, max int) { *dst = S(back[lo:hi:max]) }";

/// Parameter slots of the scanned callee, in the order of [`ScanReplay::params`].
pub fn callee_params<'p>(
    program: &'p Program,
    harness: &Func,
) -> Result<Vec<&'p LocalDecl>, String> {
    let callee = harness
        .body
        .iter()
        .rev()
        .find_map(|stmt| match stmt {
            Stmt::Call { callee, .. } if callee.kind == CalleeKind::Func => Some(callee.func),
            _ => None,
        })
        .ok_or("scan harness has no call")?;
    let func = program.func(callee).map_err(|e| e.to_string())?;
    func.params
        .iter()
        .map(|id| {
            func.locals
                .get(id.index())
                .ok_or_else(|| "callee parameter out of range".to_owned())
        })
        .collect()
}

pub fn render(
    program: &Program,
    replay: &ScanReplay,
    params: &[&LocalDecl],
    inputs: &[(String, ReplayValue)],
    objects: &[ReplayObject],
) -> Result<ScanTest, String> {
    if params.len() != replay.params.len() {
        return Err("callee parameters do not match the scanned declaration".into());
    }
    let values: HashMap<&str, &ReplayValue> = inputs
        .iter()
        .map(|(name, value)| (name.as_str(), value))
        .collect();
    let mut setup = Builder {
        inaccessible: replay
            .params
            .iter()
            .flat_map(|param| {
                param
                    .inaccessible
                    .iter()
                    .map(|path| format!("{}{path}", param.name))
            })
            .collect(),
        program,
        objects,
        backings: merged_backings(inputs.iter().map(|(_, value)| value))?,
        lines: Vec::new(),
        pointers: HashMap::new(),
        windows: HashMap::new(),
        helpers: HashSet::new(),
    };
    let mut args = Vec::with_capacity(params.len());
    for (i, (local, param)) in params.iter().zip(&replay.params).enumerate() {
        let arg = format!("tminusArg{i}");
        setup.lines.push(format!("var {arg} {}", param.ty));
        // Blank and unnamed parameters keep the zero value the harness passes.
        if !local.name.is_empty() && local.name != "_" {
            let value = values
                .get(local.name.as_str())
                .ok_or_else(|| format!("no replay value for input {}", local.name))?;
            setup.emit(&arg, &param.name, local.ty, value)?;
        }
        args.push(arg);
    }
    if replay.variadic
        && let Some(last) = args.last_mut()
    {
        last.push_str("...");
    }
    let call = match (replay.method, args.split_first()) {
        (true, Some((recv, rest))) => format!("{recv}.{}({})", replay.func, rest.join(", ")),
        (true, None) => return Err("method without a receiver".into()),
        (false, _) => format!("{}({})", replay.func, args.join(", ")),
    };
    Ok(ScanTest {
        package: replay.package.clone(),
        imports: replay
            .imports
            .iter()
            .map(|i| (i.name.clone(), i.path.clone()))
            .collect(),
        setup: setup.lines,
        call,
        helpers: [ALLOC, SHARE, MAKE, WINDOW]
            .into_iter()
            .filter(|source| setup.helpers.contains(source))
            .map(str::to_owned)
            .collect(),
    })
}

/// Longest consistent prefix of each backing allocation across its slice windows.
fn merged_backings<'v>(
    values: impl Iterator<Item = &'v ReplayValue>,
) -> Result<BTreeMap<usize, &'v [ReplayValue]>, String> {
    fn visit<'v>(
        value: &'v ReplayValue,
        out: &mut BTreeMap<usize, &'v [ReplayValue]>,
    ) -> Result<(), String> {
        match value {
            ReplayValue::Struct(items) | ReplayValue::Array(items) => {
                for item in items {
                    visit(item, out)?;
                }
            }
            ReplayValue::Pointer(Some((_, pointee))) => visit(pointee, out)?,
            ReplayValue::Slice(Some(slice)) => {
                let backing = out.entry(slice.object).or_default();
                if let Some(i) = backing
                    .iter()
                    .zip(&slice.contents)
                    .position(|(a, b)| a != b)
                {
                    return Err(format!(
                        "inconsistent overlapping values in storage object {} at index {i}",
                        slice.object
                    ));
                }
                if slice.contents.len() > backing.len() {
                    *backing = &slice.contents;
                }
            }
            _ => {}
        }
        Ok(())
    }
    let mut out = BTreeMap::new();
    for value in values {
        visit(value, &mut out)?;
    }
    Ok(out)
}

struct Builder<'a> {
    program: &'a Program,
    inaccessible: HashSet<String>,
    objects: &'a [ReplayObject],
    backings: BTreeMap<usize, &'a [ReplayValue]>,
    lines: Vec<String>,
    /// Expression and pointee of each pointer object already materialized.
    pointers: HashMap<u64, (String, ReplayValue)>,
    /// Slice expression of each allocation already materialized.
    windows: HashMap<usize, String>,
    helpers: HashSet<&'static str>,
}

impl<'a> Builder<'a> {
    fn ty(&self, id: TypeId) -> Result<&'a Type, String> {
        self.program.underlying(id).map_err(|e| e.to_string())
    }

    /// Assigns `value` to the addressable Go expression `place`, which holds a zero value.
    fn emit(
        &mut self,
        place: &str,
        path: &str,
        ty: TypeId,
        value: &ReplayValue,
    ) -> Result<(), String> {
        if self.inaccessible.contains(path) {
            return if is_zero(value) {
                Ok(())
            } else {
                Err(format!("model sets field {path} of another package"))
            };
        }
        match (self.ty(ty)?, value) {
            (Type::Struct { fields }, ReplayValue::Struct(values)) => {
                for (field, value) in fields.iter().zip(values) {
                    // Go ignores blank fields, including in comparisons.
                    if field.name != "_" {
                        self.emit(
                            &format!("{place}.{}", field.name),
                            &format!("{path}.{}", field.name),
                            field.ty,
                            value,
                        )?;
                    }
                }
            }
            (Type::Array { elem, .. }, ReplayValue::Array(items)) => {
                for (i, item) in items.iter().enumerate() {
                    self.emit(&format!("{place}[{i}]"), &format!("{path}[]"), *elem, item)?;
                }
            }
            (
                Type::Pointer { .. } | Type::Slice { .. },
                ReplayValue::Pointer(None) | ReplayValue::Slice(None),
            ) => {}
            (Type::Pointer { elem, .. }, ReplayValue::Pointer(Some((id, pointee)))) => {
                self.pointer(place, path, *elem, *id, pointee)?;
            }
            (Type::Slice { .. }, ReplayValue::Slice(Some(slice))) => self.slice(place, slice)?,
            (_, scalar) => {
                if let Some(literal) = literal(scalar)? {
                    self.lines.push(format!("{place} = {literal}"));
                }
            }
        }
        Ok(())
    }

    fn object(&self, index: usize) -> Result<&'a ReplayObject, String> {
        self.objects
            .get(index)
            .ok_or_else(|| format!("unknown storage object {index}"))
    }

    fn pointer(
        &mut self,
        place: &str,
        path: &str,
        elem: TypeId,
        id: u64,
        pointee: &ReplayValue,
    ) -> Result<(), String> {
        if let Some((source, seen)) = self.pointers.get(&id) {
            if seen != pointee {
                return Err(format!("inconsistent overlapping values in object #{id}"));
            }
            self.helpers.insert(SHARE);
            self.lines.push(format!("tminusShare(&{place}, {source})"));
            return Ok(());
        }
        let index = id
            .checked_sub(1)
            .and_then(|i| usize::try_from(i).ok())
            .ok_or_else(|| format!("invalid object #{id}"))?;
        let object = self.object(index)?;
        if let Some(global) = &object.global {
            self.helpers.insert(SHARE);
            self.lines.push(format!("tminusShare(&{place}, &{global})"));
        } else if object.input {
            self.helpers.insert(ALLOC);
            self.lines.push(format!("tminusAlloc(&{place})"));
            self.emit(&format!("(*{place})"), &format!("{path}*"), elem, pointee)?;
        } else {
            return Err(format!(
                "unsupported global alias: {place} selects storage outside the inputs"
            ));
        }
        self.pointers
            .insert(id, (place.to_owned(), pointee.clone()));
        Ok(())
    }

    fn slice(&mut self, place: &str, slice: &ReplaySlice) -> Result<(), String> {
        if slice.len > slice.cap {
            return Err("slice length exceeds capacity".into());
        }
        let max = slice
            .offset
            .checked_add(slice.cap)
            .ok_or("slice window overflows")?;
        let hi = slice.offset + slice.len;
        let object = self.object(slice.object)?;
        if object.input
            && object.global.is_none()
            && max > self.backings[&slice.object].len() as u64
        {
            return Err("slice window exceeds input backing length".into());
        }
        let back = match self.windows.get(&slice.object) {
            Some(back) => back.clone(),
            None => {
                let back = if let Some(global) = &object.global {
                    format!("{global}[:]")
                } else if object.input {
                    let back = format!("tminusBacking{}", self.windows.len());
                    let contents = self.backings[&slice.object];
                    self.lines.push(format!(
                        "{back} := tminusMakeLike({place}, {})",
                        contents.len()
                    ));
                    for (i, item) in contents.iter().enumerate() {
                        if let Some(literal) = literal(item)? {
                            self.lines.push(format!("{back}[{i}] = {literal}"));
                        }
                    }
                    self.helpers.insert(MAKE);
                    back
                } else {
                    return Err(format!(
                        "unsupported global alias: {place} selects storage outside the inputs"
                    ));
                };
                self.windows.insert(slice.object, back.clone());
                back
            }
        };
        self.helpers.insert(WINDOW);
        self.lines.push(format!(
            "tminusWindow(&{place}, {back}, {}, {hi}, {max})",
            slice.offset
        ));
        Ok(())
    }
}

fn is_zero(value: &ReplayValue) -> bool {
    match value {
        ReplayValue::Struct(items) | ReplayValue::Array(items) => items.iter().all(is_zero),
        ReplayValue::Pointer(p) => p.is_none(),
        ReplayValue::Slice(s) => s.is_none(),
        ReplayValue::Int(n) => n == "0",
        ReplayValue::Bytes(bytes) => bytes.is_empty(),
        ReplayValue::Bool(b) => !b,
    }
}

/// Go literal for a scalar, or `None` for its zero value.
fn literal(value: &ReplayValue) -> Result<Option<String>, String> {
    Ok(match value {
        ReplayValue::Int(n) => (n != "0").then(|| n.clone()),
        ReplayValue::Bool(b) => b.then(|| "true".into()),
        ReplayValue::Bytes(bytes) => (!bytes.is_empty()).then(|| go_string(bytes)),
        other => return Err(format!("expected a scalar replay value, got {other:?}")),
    })
}

/// Go string literal that preserves arbitrary bytes.
fn go_string(bytes: &[u8]) -> String {
    let mut out = String::from("\"");
    for &b in bytes {
        match b {
            b'"' | b'\\' => {
                out.push('\\');
                out.push(b as char);
            }
            b' '..=b'~' => out.push(b as char),
            _ => out.push_str(&format!("\\x{b:02x}")),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use tminus_ir::ir::{Field, ReplayImport, ReplayParam};

    fn program(types: Vec<Type>) -> Program {
        let mut program = tminus_ir::parse_program(include_bytes!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap()
        .into_inner();
        program.types = types;
        program
    }

    fn local(name: &str, ty: u32) -> LocalDecl {
        serde_json::from_value(serde_json::json!({"name": name, "type": ty})).unwrap()
    }

    fn replay(params: &[(&str, &str)]) -> ScanReplay {
        ScanReplay {
            package: "p".into(),
            func: "F".into(),
            method: false,
            variadic: false,
            params: params
                .iter()
                .map(|(name, ty)| ReplayParam {
                    name: (*name).into(),
                    ty: (*ty).into(),
                    inaccessible: vec![],
                })
                .collect(),
            imports: vec![ReplayImport {
                name: "tminusImport0".into(),
                path: "example.org/q".into(),
            }],
            skip: None,
        }
    }

    fn int(n: i64) -> ReplayValue {
        ReplayValue::Int(n.to_string())
    }

    fn slice(
        object: usize,
        offset: u64,
        len: u64,
        cap: u64,
        contents: Vec<ReplayValue>,
    ) -> ReplayValue {
        ReplayValue::Slice(Some(ReplaySlice {
            object,
            offset,
            len,
            cap,
            contents,
        }))
    }

    const INPUT: ReplayObject = ReplayObject {
        input: true,
        global: None,
    };

    #[test]
    fn rebuilds_offset_windows_capacity_elements_and_nil_slices() {
        let program = program(vec![
            Type::Int {
                bits: 64,
                signed: true,
            },
            Type::Slice {
                elem: tminus_ir::ir::TypeId(0),
            },
        ]);
        let (a, b, c) = (local("a", 1), local("b", 1), local("c", 1));
        let mut contents: Vec<_> = (0..40).map(|_| int(0)).collect();
        contents[1] = int(7);
        contents[33] = int(-2);
        let test = render(
            &program,
            &replay(&[("a", "[]int"), ("b", "Ints"), ("c", "[]int")]),
            &[&a, &b, &c],
            &[
                ("a".into(), slice(0, 1, 2, 39, contents.clone())),
                ("b".into(), slice(0, 0, 0, 40, contents)),
                ("c".into(), ReplayValue::Slice(None)),
            ],
            &[INPUT],
        )
        .unwrap();
        assert_eq!(
            test.setup,
            [
                "var tminusArg0 []int",
                "tminusBacking0 := tminusMakeLike(tminusArg0, 40)",
                "tminusBacking0[1] = 7",
                "tminusBacking0[33] = -2",
                "tminusWindow(&tminusArg0, tminusBacking0, 1, 3, 40)",
                "var tminusArg1 Ints",
                "tminusWindow(&tminusArg1, tminusBacking0, 0, 0, 40)",
                "var tminusArg2 []int",
            ]
        );
        assert_eq!(test.call, "F(tminusArg0, tminusArg1, tminusArg2)");
        assert_eq!(test.helpers, [MAKE, WINDOW]);
        assert_eq!(
            test.imports,
            [("tminusImport0".into(), "example.org/q".into())]
        );
    }

    #[test]
    fn rejects_invalid_windows() {
        let program = program(vec![Type::Bool, Type::Slice { elem: TypeId(0) }]);
        for (offset, len, cap) in [(0, 2, 1), (1, 0, 1)] {
            let s = local("s", 1);
            assert!(
                render(
                    &program,
                    &replay(&[("s", "[]bool")]),
                    &[&s],
                    &[(
                        "s".into(),
                        slice(0, offset, len, cap, vec![ReplayValue::Bool(false)])
                    )],
                    &[INPUT]
                )
                .is_err()
            );
        }
    }

    #[test]
    fn inaccessible_fields_require_zero() {
        let program = program(vec![
            Type::Bool,
            Type::Struct {
                fields: vec![Field {
                    name: "x".into(),
                    ty: TypeId(0),
                }],
            },
        ]);
        let mut meta = replay(&[]);
        meta.params.push(
            serde_json::from_value(
                serde_json::json!({"name":"p","type":"q.T","inaccessible":[".x"]}),
            )
            .unwrap(),
        );
        let p = local("p", 1);
        let render_field = |v| {
            render(
                &program,
                &meta,
                &[&p],
                &[("p".into(), ReplayValue::Struct(vec![ReplayValue::Bool(v)]))],
                &[],
            )
        };
        assert_eq!(render_field(false).unwrap().setup.len(), 1);
        assert_eq!(
            render_field(true).unwrap_err(),
            "model sets field p.x of another package"
        );
    }

    #[test]
    fn shares_pointer_objects_and_types_scalar_pointees() {
        let program = program(vec![
            Type::Int {
                bits: 64,
                signed: true,
            },
            Type::Pointer {
                elem: tminus_ir::ir::TypeId(0),
                zero_size: false,
            },
            Type::Struct {
                fields: ["x", "_"]
                    .map(|name| Field {
                        name: name.into(),
                        ty: tminus_ir::ir::TypeId(0),
                    })
                    .into(),
            },
        ]);
        let (recv, p, q, blank, s) = (
            local("recv", 1),
            local("p", 1),
            local("q", 1),
            local("_", 1),
            local("s", 2),
        );
        let pointer = ReplayValue::Pointer(Some((1, Box::new(int(4)))));
        let mut meta = replay(&[
            ("recv", "*T"),
            ("p", "*int"),
            ("q", "Ptr"),
            ("_", "*int"),
            ("s", "S"),
        ]);
        meta.method = true;
        meta.func = "M".into();
        meta.variadic = true;
        let test = render(
            &program,
            &meta,
            &[&recv, &p, &q, &blank, &s],
            &[
                ("recv".into(), ReplayValue::Pointer(None)),
                ("p".into(), pointer.clone()),
                ("q".into(), pointer),
                ("s".into(), ReplayValue::Struct(vec![int(5), int(9)])),
            ],
            &[INPUT],
        )
        .unwrap();
        assert_eq!(
            test.setup,
            [
                "var tminusArg0 *T",
                "var tminusArg1 *int",
                "tminusAlloc(&tminusArg1)",
                "(*tminusArg1) = 4",
                "var tminusArg2 Ptr",
                "tminusShare(&tminusArg2, tminusArg1)",
                "var tminusArg3 *int",
                "var tminusArg4 S",
                "tminusArg4.x = 5",
            ]
        );
        assert_eq!(
            test.call,
            "tminusArg0.M(tminusArg1, tminusArg2, tminusArg3, tminusArg4...)"
        );
    }

    #[test]
    fn rejects_storage_it_cannot_rebuild() {
        let program = program(vec![
            Type::Int {
                bits: 64,
                signed: true,
            },
            Type::Pointer {
                elem: tminus_ir::ir::TypeId(0),
                zero_size: false,
            },
            Type::Slice {
                elem: tminus_ir::ir::TypeId(0),
            },
        ]);
        let (p, a, b) = (local("p", 1), local("a", 2), local("b", 2));
        let outside = ReplayObject::default();
        let err = render(
            &program,
            &replay(&[("p", "*int")]),
            &[&p],
            &[(
                "p".into(),
                ReplayValue::Pointer(Some((1, Box::new(int(1))))),
            )],
            &[outside],
        )
        .unwrap_err();
        assert!(err.starts_with("unsupported global alias"), "{err}");
        let err = render(
            &program,
            &replay(&[("a", "[]int"), ("b", "[]int")]),
            &[&a, &b],
            &[
                ("a".into(), slice(0, 0, 1, 1, vec![int(1)])),
                ("b".into(), slice(0, 0, 1, 1, vec![int(2)])),
            ],
            &[INPUT],
        )
        .unwrap_err();
        assert!(err.starts_with("inconsistent overlapping values"), "{err}");
    }

    #[test]
    fn reuses_package_storage() {
        let program = program(vec![
            Type::Int {
                bits: 8,
                signed: false,
            },
            Type::Slice {
                elem: tminus_ir::ir::TypeId(0),
            },
            Type::Pointer {
                elem: tminus_ir::ir::TypeId(0),
                zero_size: false,
            },
        ]);
        let (s, p) = (local("s", 1), local("p", 2));
        let global = ReplayObject {
            input: false,
            global: Some("table".into()),
        };
        let test = render(
            &program,
            &replay(&[("s", "[]byte"), ("p", "*byte")]),
            &[&s, &p],
            &[
                ("s".into(), slice(0, 2, 1, 2, vec![int(1); 4])),
                (
                    "p".into(),
                    ReplayValue::Pointer(Some((1, Box::new(int(3))))),
                ),
            ],
            &[global.clone(), global],
        )
        .unwrap();
        assert_eq!(
            test.setup,
            [
                "var tminusArg0 []byte",
                "tminusWindow(&tminusArg0, table[:], 2, 3, 4)",
                "var tminusArg1 *byte",
                "tminusShare(&tminusArg1, &table)",
            ]
        );
    }

    #[test]
    fn quotes_arbitrary_bytes() {
        assert_eq!(go_string(b"a\"\\\n\xff"), r#""a\"\\\x0a\xff""#);
    }
}
