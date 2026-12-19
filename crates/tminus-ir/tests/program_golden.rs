use tminus_ir::IrError;
use tminus_ir::ir::{LocalId, Operand, Place, Program, Stmt, StmtId, Type, TypeId, ValueId};

#[test]
fn reads_go_program() {
    let program: Program = serde_json::from_str(include_str!(
        "../../../internal/ir/testdata/program.golden.json"
    ))
    .unwrap();
    assert!(program.init_funcs.is_empty());
    assert!(program.funcs[program.global_init.index()].body.is_empty());
    let spec = &program.specs[0];
    let func = &program.funcs[spec.harness.index()];
    assert_eq!(func.name, spec.id);
    assert_eq!(spec.func_loop_fuel[&spec.harness], 3);
    let [
        Stmt::Assign {
            origin,
            dst: Place::Local { local: LocalId(0) },
            src:
                Operand::Const {
                    ty,
                    int: Some(wide),
                    ..
                },
            ..
        },
        Stmt::Load { .. },
        Stmt::AddrOf {
            src: Place::Index { base, .. },
            ..
        },
        Stmt::New { .. },
        Stmt::Assign {
            dst: Place::Deref { .. },
            ..
        },
        Stmt::Eval { .. },
        Stmt::Choose { .. },
        Stmt::Assume { .. },
        Stmt::Raw { .. },
        Stmt::Assert {
            origin: assertion,
            cond: Operand::Value { id: ValueId(5) },
            ..
        },
        Stmt::Loop { body, .. },
        Stmt::Trap { .. },
        Stmt::Call { callee, .. },
        Stmt::Jump { target, .. },
        Stmt::Label { target: label, .. },
        Stmt::Return { .. },
    ] = func.body.as_slice()
    else {
        panic!("unexpected harness body")
    };
    assert_eq!(origin.stmt, StmtId(0));
    let span = origin.span.unwrap();
    assert_eq!((span.line, span.col), (2, 5));
    assert_eq!((span.file.0, span.start, span.end), (1, 17, 29));
    assert_eq!(program.files[span.file.index()].path, "wide.go");
    assert_eq!(wide, "36893488147419103232");
    assert_eq!(func.locals[0].ty, *ty);
    assert!(matches!(
        program.types[ty.index()],
        Type::Int {
            bits: 128,
            signed: true
        }
    ));
    assert!(
        matches!(base.as_ref(), Place::FieldOf { base, field: 0 } if matches!(base.as_ref(), Place::Global { .. }))
    );
    let path = assertion.spec.as_ref().unwrap();
    assert_eq!(assertion.stmt, StmtId(9));
    assert_eq!(path.spec, spec.id);
    assert_eq!(path.field, "postconditions[0]");
    assert_eq!(func.values[5], TypeId(1));
    assert!(matches!(body.as_slice(), [Stmt::If { then, els, .. }] if
        matches!(then.as_slice(), [Stmt::Break { .. }]) && matches!(els.as_slice(), [Stmt::Continue { .. }])));
    assert_eq!(callee.func, program.global_init);
    assert_eq!(target, label);
}

fn quotient() -> Program {
    serde_json::from_str(include_str!(
        "../../../testdata/quotient/quotient.program.golden.json"
    ))
    .unwrap()
}

#[test]
fn rejects_out_of_range_spec_harness() {
    let mut program = quotient();
    program.specs[0].harness = tminus_ir::ir::FuncId(program.funcs.len() as u32);
    assert!(
        matches!(program.validate(), Err(IrError::InvalidIr(msg)) if msg.contains("specs[0].harness"))
    );
}

#[test]
fn requires_globals_but_accepts_null_and_arrays() {
    use serde_json::json;

    let mut wire: serde_json::Value = serde_json::from_str(include_str!(
        "../../../testdata/quotient/quotient.program.golden.json"
    ))
    .unwrap();
    let parse =
        |wire: &serde_json::Value| tminus_ir::parse_program(&serde_json::to_vec(wire).unwrap());
    wire.as_object_mut().unwrap().remove("globals");
    assert!(
        matches!(parse(&wire), Err(IrError::InvalidIr(msg)) if msg.contains("missing field `globals`"))
    );
    for (globals, expected) in [
        (json!(null), false),
        (json!([]), false),
        (json!([{"name": "g", "type": 0}]), true),
    ] {
        wire["globals"] = globals;
        assert_eq!(!parse(&wire).unwrap().globals.is_empty(), expected);
    }
}

fn empty_iface(open: bool, implementors: Vec<TypeId>) -> Type {
    Type::Interface {
        open,
        inferred: false,
        method_count: 0,
        exceeded_limit: 0,
        methods: vec![],
        implementors,
    }
}

#[test]
fn validates_pointer_size_from_direct_ir() {
    use serde_json::json;

    let mut wire = json!({
        "version": tminus_ir::ir::VERSION, "files": [], "types": [
            {"kind":"int", "bits":64, "signed":true},
            {"kind":"array", "len":0, "elem":0},
            {"kind":"named", "name":"Empty", "underlying":1},
            {"kind":"pointer", "elem":2}
        ],
        "funcs":[], "global_init":0, "globals":[], "init_funcs":[], "specs":[]
    });
    let check =
        |wire: &serde_json::Value| tminus_ir::parse_program(&serde_json::to_vec(wire).unwrap());
    let reject = |wire: &serde_json::Value| {
        assert!(matches!(check(wire), Err(IrError::InvalidIr(msg)) if msg.contains("zero_size")));
    };
    reject(&wire);
    wire["types"][3]["elem"] = 1.into();
    wire["types"][3]["zero_size"] = false.into();
    reject(&wire);
    wire["types"][3]["zero_size"] = true.into();
    check(&wire).unwrap();
    wire["types"][1]["len"] = 1.into();
    reject(&wire);
    wire["types"][1] = json!({"kind":"struct","fields":[{"name":"X", "type":0}]});
    reject(&wire);
    wire["types"][1] = json!({"kind":"struct","fields":[]});
    // An empty projection may hide a nonzero field.
    check(&wire).unwrap();
    wire["types"][3]["zero_size"] = false.into();
    check(&wire).unwrap();
}

#[test]
fn validates_concrete_candidates_after_deserialization() {
    let mut p = quotient();
    p.types.extend([
        empty_iface(true, vec![TypeId(4)]),
        Type::Named {
            name: "I".into(),
            underlying: TypeId(2),
        },
        Type::Named {
            name: "J".into(),
            underlying: TypeId(3),
        },
    ]);
    assert_eq!(
        p.check(),
        Err(IrError::InvalidIr(
            "types[2].implementors[0]: type 4 must be concrete".into()
        ))
    );
    if let Type::Interface { implementors, .. } = &mut p.types[2] {
        implementors[0] = TypeId(99);
    }
    assert_eq!(
        p.check(),
        Err(IrError::InvalidIr(
            "types[2].implementors[0]: invalid type 99".into()
        ))
    );
}

#[test]
fn validates_type_test_membership() {
    for op in ["type_is", "type_assert"] {
        for (open, target, valid) in [(false, 0, false), (false, 1, true), (true, 0, true)] {
            let mut p = quotient();
            p.types.push(empty_iface(open, vec![TypeId(1)]));
            p.funcs[1].body.push(
                serde_json::from_value(serde_json::json!({
                    "kind":"eval","stmt":42,"op":op,"dst":0,"type":target,
                    "args":[{"kind":"const","type":2}]
                }))
                .unwrap(),
            );
            let result = p.check();
            if valid {
                result.unwrap()
            } else {
                let msg = result.unwrap_err().to_string();
                assert!(
                    msg.contains("funcs[1] stmt 42") && msg.contains("outside implementors"),
                    "{msg}"
                );
            }
        }
    }
}

#[test]
fn validates_terminal_unsupported_trap() {
    use serde_json::{Value, json};
    let mut wire: Value = serde_json::from_str(include_str!(
        "../../../testdata/quotient/quotient.program.golden.json"
    ))
    .unwrap();
    let trap = json!({"kind":"trap","stmt":0,"trap":"unsupported","reason":"external call",
        "span":{"file":0,"start":0,"end":1,"line":1,"col":1},"cond":{"kind":"const","type":1,"bool":true}});
    let body = &mut wire["funcs"][1]["body"];
    *body = json!([trap]);
    let parse = |wire: &Value| tminus_ir::parse_program(&serde_json::to_vec(wire).unwrap());
    assert!(!parse(&wire).unwrap().funcs[1].falls_through());
    for (field, invalid) in [
        ("reason", Value::Null),
        ("reason", json!("")),
        ("span", Value::Null),
        ("cond", json!({"kind":"const","type":0,"bool":true})),
        ("cond", json!({"kind":"const","type":1,"bool":false})),
        ("cond", json!({"kind":"value","id":1})),
        ("trap", json!("no_panic")),
    ] {
        let mut bad = wire.clone();
        bad["funcs"][1]["body"][0][field] = invalid;
        assert!(parse(&bad).is_err(), "{field}");
    }
}
