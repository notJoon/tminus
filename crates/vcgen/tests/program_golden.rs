use vcgen::ir::{LocalId, Operand, Place, Program, Stmt, StmtId, Type, TypeId, ValueId};

#[test]
fn reads_go_program() {
    let program: Program = serde_json::from_str(include_str!(
        "../../../internal/ir/testdata/program.golden.json"
    ))
    .unwrap();
    assert!(program.init_funcs.is_empty());
    assert!(
        program.funcs[program.global_init.0 as usize]
            .body
            .is_empty()
    );
    let spec = &program.specs[0];
    let func = &program.funcs[spec.harness.0 as usize];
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
    assert_eq!(program.files[span.file.0 as usize].path, "wide.go");
    assert_eq!(wide, "36893488147419103232");
    assert_eq!(func.locals[0].ty, *ty);
    assert!(matches!(
        program.types[ty.0 as usize],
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

#[test]
fn validates_concrete_candidates_after_deserialization() {
    let mut p: Program = serde_json::from_str(include_str!(
        "../../../testdata/quotient/quotient.program.golden.json"
    ))
    .unwrap();
    p.types.extend([
        Type::Interface {
            open: true,
            inferred: false,
            method_count: 0,
            exceeded_limit: 0,
            methods: vec![],
            implementors: vec![TypeId(4)],
        },
        Type::Named {
            name: "I".into(),
            underlying: TypeId(2),
            methods: vec![],
        },
        Type::Named {
            name: "J".into(),
            underlying: TypeId(3),
            methods: vec![],
        },
    ]);
    assert_eq!(
        vcgen::validate(&p),
        Err(vcgen::VcError::InvalidIr(
            "types[2].implementors[0]: type 4 must be concrete".into()
        ))
    );
    if let Type::Interface { implementors, .. } = &mut p.types[2] {
        implementors[0] = TypeId(99);
    }
    assert_eq!(
        vcgen::validate(&p),
        Err(vcgen::VcError::InvalidIr(
            "types[2].implementors[0]: invalid type 99".into()
        ))
    );
}

#[test]
fn validates_type_test_membership() {
    for op in ["type_is", "type_assert"] {
        for (open, target, valid) in [(false, 0, false), (false, 1, true), (true, 0, true)] {
            let mut p: Program = serde_json::from_str(include_str!(
                "../../../testdata/quotient/quotient.program.golden.json"
            ))
            .unwrap();
            p.types.push(Type::Interface {
                open,
                inferred: false,
                method_count: 0,
                methods: vec![],
                implementors: vec![TypeId(1)],
                exceeded_limit: 0,
            });
            p.funcs[1].body.push(serde_json::from_value(serde_json::json!({"kind":"eval","stmt":42,"op":op,"dst":0,"type":target,"args":[{"kind":"const","type":2}]})).unwrap());
            let result = vcgen::validate(&p);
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
fn interface_convert_requires_one_operand() {
    let mut p: Program = serde_json::from_str(include_str!(
        "../../../testdata/quotient/quotient.program.golden.json"
    ))
    .unwrap();
    p.types.push(Type::Interface {
        open: true,
        inferred: false,
        method_count: 0,
        methods: vec![],
        implementors: vec![],
        exceeded_limit: 0,
    });
    let f = p.specs[0].harness.0 as usize;
    p.funcs[f].body.insert(
        0,
        serde_json::from_value(
            serde_json::json!({"kind":"eval","stmt":42,"op":"convert","dst":0,"type":2,"args":[]}),
        )
        .unwrap(),
    );
    let err = vcgen::generate(&p, &p.specs[0]).unwrap_err().to_string();
    assert!(
        err.contains("stmt#42") && err.contains("convert expects one operand"),
        "{err}"
    );
}
