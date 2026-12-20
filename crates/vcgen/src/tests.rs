use serde_json::{Value, json};
use tminus_ir::IrError;
use tminus_ir::ir::{Operand, Program, Stmt, Type, TypeId};
use tminus_ir::term::TermOp;

use crate::{VcError, generate};

const QUOTIENT: &str = include_str!("../../../testdata/quotient/quotient.program.golden.json");

fn quotient_json() -> Value {
    serde_json::from_str(QUOTIENT).unwrap()
}

fn check(wire: Value) -> tminus_ir::CheckedProgram {
    let p: Program = serde_json::from_value(wire).unwrap();
    p.validate().unwrap()
}

#[test]
fn only_normal_initialization_enters_the_harness() {
    let mut wire = quotient_json();
    let init = wire["global_init"].as_u64().unwrap() as usize;
    let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
    wire["specs"][0]["allow_panic"] = json!(true);
    wire["funcs"][harness]["body"] =
        json!([{"kind":"assert","stmt":0,"cond":{"kind":"const","type":1,"bool":false}}]);
    for (body, expected) in [
        (
            json!([{"kind":"return","stmt":0,"vals":[]}]),
            tminus_ir::ObligationKind::Postcondition,
        ),
        (
            json!([{"kind":"trap","stmt":0,"trap":"no_panic","cond":{"kind":"const","type":1,"bool":true}}]),
            tminus_ir::ObligationKind::Trap(tminus_ir::ir::TrapKind::Panic),
        ),
    ] {
        wire["funcs"][init]["body"] = body;
        let vc = generate(&check(wire.clone()), 0).unwrap();
        assert_eq!(vc.obligations.len(), 1);
        assert_eq!(vc.obligations[0].kind, expected);
    }
}

#[test]
fn failed_initialization_does_not_discard_contract_validation() {
    let mut wire = quotient_json();
    wire["contract_targets"] = json!(["Unused"]);
    wire["specs"][0]["contracts"] = json!({"0":[{"text":"true","symbols":[],"literals":[]}]});
    wire["funcs"][0]["body"] = json!([{"kind":"trap","stmt":0,"trap":"no_panic","cond":{"kind":"const","type":1,"bool":true}}]);
    let error = generate(&check(wire), 0).unwrap_err();
    assert!(
        error.to_string().contains("no predicate applied"),
        "{error}"
    );
}

#[test]
fn assigning_a_slice_on_a_symbolic_branch_merges_the_length() {
    let mut wire = quotient_json();
    let types = wire["types"].as_array_mut().unwrap();
    let (array, pointer, slice) = (types.len(), types.len() + 1, types.len() + 2);
    types.extend([
        json!({"kind":"array","len":1,"elem":0}),
        json!({"kind":"pointer","elem":array}),
        json!({"kind":"slice","elem":0}),
    ]);
    let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
    wire["funcs"][harness]["locals"] = json!([{"name":"s","type":slice}]);
    wire["funcs"][harness]["values"] = json!([pointer, slice, 1, slice, 0, 1]);
    wire["funcs"][harness]["body"] = json!([
        {"kind":"new","stmt":0,"dst":0,"type":array},
        {"kind":"eval","stmt":1,"dst":1,"op":"slice","type":slice,"args":[
            {"kind":"value","id":0},{"kind":"const","type":0,"int":"0"},{"kind":"const","type":0,"int":"1"}]},
        {"kind":"choose","stmt":2,"dst":2},
        {"kind":"if","stmt":3,"cond":{"kind":"value","id":2},"else":[],
         "then":[{"kind":"assign","stmt":4,"dst":{"kind":"local","local":0},"src":{"kind":"value","id":1}}]},
        {"kind":"load","stmt":5,"dst":3,"src":{"kind":"local","local":0}},
        {"kind":"eval","stmt":6,"dst":4,"op":"len","type":0,"args":[{"kind":"value","id":3}]},
        {"kind":"eval","stmt":7,"dst":5,"op":"eq","type":1,"args":[
            {"kind":"value","id":4},{"kind":"const","type":0,"int":"1"}]},
        {"kind":"assert","stmt":8,"cond":{"kind":"value","id":5}}
    ]);
    let p = check(wire);
    let vc = generate(&p, 0).unwrap();
    let predicate = &vc.terms[vc.obligations[0].predicate];
    let length = &vc.terms[predicate.args[0]];
    assert_eq!(length.op, TermOp::Ite);
}

#[test]
fn allocate_checks_loop_addresses() {
    let mut wire = quotient_json();
    for block in ["head", "body", "post"] {
        let mut stmt = json!({
            "kind": "loop", "stmt": 0, "head": [], "body": [], "post": [],
            "cond": {"kind": "const", "type": 1, "bool": true}
        });
        stmt[block] = json!([{"kind": "addr_of", "stmt": 1, "dst": 0, "src": {"kind": "local", "local": 999}}]);
        wire["funcs"][1]["body"] = json!([stmt]);
        let p = check(wire.clone());
        let err = generate(&p, 0).unwrap_err();
        assert!(
            matches!(&err, VcError::Ir(IrError::InvalidIr(s)) if s.contains("local")),
            "{block}: {err}"
        );
    }
}

#[test]
fn returns_keeps_the_same_post_result_across_call_boundaries() {
    let mut wire = quotient_json();
    wire["funcs"][1]["results"][0] = 1.into();
    wire["funcs"][1]["values"][0] = 1.into();
    wire["funcs"][2]["values"][3] = 1.into();
    wire["funcs"][2]["body"][6]["text"] = "post_r".into();
    wire["funcs"][1]["body"] = json!([
        {"kind":"choose","stmt":0,"dst":0},
        {"kind":"return","stmt":1,"vals":[{"kind":"value","id":0}]}
    ]);
    wire["funcs"][2]["body"][3] = json!({
        "kind":"trap","stmt":3,"trap":"no_panic","cond":{"kind":"value","id":1}
    });
    let mut p: Program = serde_json::from_value(wire).unwrap();
    let post_result = |p: &tminus_ir::CheckedProgram| {
        let vc = generate(p, 0).unwrap();
        let post = vc.obligations.last().unwrap().predicate;
        let result = vc.terms[post].args[1];
        vc.terms[result].clone()
    };
    let checked = p.validate().unwrap();
    let inline = post_result(&checked);
    assert!(matches!(inline.op, TermOp::Var(_)));
    p = checked.into_inner();
    p.specs[0].opaque.push("Quotient".into());
    let checked = p.validate().unwrap();
    assert_eq!(post_result(&checked), inline);
}

#[test]
fn inline_depth_counts_source_calls() {
    let mut wire = quotient_json();
    let mut functions = vec![wire["funcs"][0].clone(); 16];
    for (i, f) in functions.iter_mut().enumerate().take(15).skip(1) {
        f["body"] = json!([{"kind":"call","stmt":0,"callee":{"kind":"func","func":i+1,"iface":0,"name":""},"dsts":[],"args":[]}]);
    }
    wire["funcs"] = functions.into();
    wire["specs"][0]["harness"] = 2.into();
    let p = check(wire.clone());
    generate(&p, 0).unwrap();
    wire["specs"][0]["harness"] = 1.into();
    let p = check(wire);
    assert!(matches!(generate(&p, 0), Err(VcError::Unsupported(s)) if s.contains("depth 12")));
}

#[test]
fn later_assumption_cannot_hide_an_earlier_trap() {
    let mut program: Program = serde_json::from_str(QUOTIENT).unwrap();
    let harness = program.specs[2].harness.index();
    let body = &mut program.funcs[harness].body;
    let Stmt::Assert { origin, .. } = body.pop().unwrap() else {
        panic!("expected final postcondition");
    };
    body.push(Stmt::Assume {
        origin,
        cond: Operand::Const {
            ty: TypeId(1),
            int: None,
            string_hex: String::new(),
            bool: false,
        },
    });
    let checked = program.validate().unwrap();
    let vc = generate(&checked, 2).unwrap();
    let term = &vc.terms[vc.assumptions.last().unwrap().term];
    assert_eq!(term.op, TermOp::Implies);
    assert_eq!(term.args[0], vc.obligations[0].predicate);
}

#[test]
fn unwind_jumping_past_return_is_rejected_as_falling_through() {
    let mut wire = quotient_json();
    wire["funcs"][1]["labels"] = 1.into();
    wire["funcs"][1]["body"] = json!([
        {"kind": "unwind", "stmt": 0, "body": [{"kind": "jump", "stmt": 1, "target": 0}]},
        {"kind": "return", "stmt": 2, "vals": [{"kind": "const", "type": 0, "int": "1"}]},
        {"kind": "label", "stmt": 3, "target": 0}
    ]);
    let program = check(wire);
    let err = generate(&program, 0).unwrap_err();
    assert!(
        matches!(err, VcError::Ir(IrError::InvalidIr(ref msg)) if msg.contains("finished without returning")),
        "{err}"
    );
}

#[test]
fn interface_convert_requires_one_operand() {
    let mut p: Program = serde_json::from_str(QUOTIENT).unwrap();
    p.types.push(Type::Interface {
        open: true,
        inferred: false,
        method_count: 0,
        exceeded_limit: 0,
        methods: vec![],
        implementors: vec![],
    });
    let f = p.specs[0].harness.index();
    p.funcs[f].body.insert(
        0,
        serde_json::from_value(
            json!({"kind":"eval","stmt":42,"op":"convert","dst":0,"type":2,"args":[]}),
        )
        .unwrap(),
    );
    let checked = p.validate().unwrap();
    let err = generate(&checked, 0).unwrap_err().to_string();
    assert!(
        err.contains("stmt#42") && err.contains("convert expects one operand"),
        "{err}"
    );
}

#[test]
fn eval_not_false_folds_to_true() {
    let mut wire = quotient_json();
    let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
    wire["funcs"][harness]["values"] = json!([1]);
    wire["funcs"][harness]["body"] = json!([
        {"kind":"eval","stmt":0,"dst":0,"op":"not","type":1,"args":[{"kind":"const","type":1,"bool":false}]},
        {"kind":"assert","stmt":1,"cond":{"kind":"value","id":0}}
    ]);
    let vc = generate(&check(wire), 0).unwrap();
    assert_eq!(vc.terms[vc.obligations[0].predicate].op, TermOp::Bool(true));
    assert!(
        vc.terms
            .get_index_of(
                &TermOp::Not,
                &tminus_ir::term::Ty::Bool,
                &[crate::term::FALSE]
            )
            .is_none()
    );
}

#[test]
fn dead_branch_omits_trap_obligation() {
    let mut wire = quotient_json();
    let harness = wire["specs"][0]["harness"].as_u64().unwrap() as usize;
    wire["funcs"][harness]["values"] = json!([1]);
    let cond = json!({"kind":"value","id":0});
    wire["funcs"][harness]["body"] = json!([
        {"kind":"choose","stmt":0,"dst":0},
        {"kind":"if","stmt":1,"cond":cond,"else":[],"then":[
            {"kind":"if","stmt":2,"cond":cond,"then":[],"else":[
                {"kind":"trap","stmt":3,"trap":"no_panic","cond":{"kind":"const","type":1,"bool":true}}
            ]}
        ]},
        {"kind":"assert","stmt":4,"cond":cond}
    ]);
    let vc = generate(&check(wire), 0).unwrap();
    assert_eq!(vc.obligations.len(), 1);
    assert_eq!(
        vc.obligations[0].kind,
        tminus_ir::ObligationKind::Postcondition
    );
}

#[test]
fn internal_unsupported_trap_stops_execution() {
    use super::*;
    let program = check(quotient_json());
    let spec = &program.specs[0];
    let mut exec = Executor {
        program: &program,
        spec,
        record_replay: false,
        storage: Storage::default(),
        global_objects: Vec::new(),
        terms: Terms::new(),
        ifaces: InterfaceStore::default(),
        reports: ReportSink::default(),
        raws: vec![],
        assumptions: vec![],
        obligations: vec![],
        call_counts: HashMap::new(),
        opaque: HashMap::new(),
        explicit_panic: None,
    };
    let func = &program.funcs[0];
    let mut frame = Frame::new(FuncId(0), func, vec![], TRUE, None, &mut exec.storage).unwrap();
    let Stmt::Load { origin, .. } = &program.funcs[1].body[0] else {
        panic!("expected load")
    };
    exec.trap(&mut frame, origin, TRUE, TrapKind::Unsupported, TRUE);
    assert_eq!(frame.active(&mut exec.terms), FALSE);
    assert_eq!(exec.obligations.len(), 1);
    let ob = &exec.obligations[0];
    assert_eq!((ob.guard, ob.predicate, &ob.reason), (TRUE, FALSE, &None));
}

#[test]
fn ordinary_generation_ignores_replay_metadata() {
    let mut wire = quotient_json();
    wire["specs"][0]["replay"] = json!({"package":"p","func":"F"});
    wire["funcs"][2]["body"][0]["input"] = json!("d");
    let p = check(wire);
    assert_eq!(
        crate::generate_for_replay(&p, 0)
            .unwrap()
            .replay_inputs
            .len(),
        1
    );
    let vc = generate(&p, 0).unwrap();
    assert!(vc.replay_inputs.is_empty() && vc.replay_objects.is_empty());
}
