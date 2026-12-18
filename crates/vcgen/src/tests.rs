use serde_json::{Value, json};

use crate::ir::{Operand, Program, Stmt, TypeId};
use crate::term::TermOp;
use crate::{VcError, generate};

const QUOTIENT: &str = include_str!("../../../testdata/quotient/quotient.program.golden.json");

fn quotient_json() -> Value {
    serde_json::from_str(QUOTIENT).unwrap()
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
    let p: Program = serde_json::from_value(wire).unwrap();
    let vc = generate(&p, &p.specs[0]).unwrap();
    let predicate = &vc.terms[vc.obligations[0].predicate.0 as usize];
    let length = &vc.terms[predicate.args[0].0 as usize];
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
        let p: Program = serde_json::from_value(wire.clone()).unwrap();
        let err = generate(&p, &p.specs[0]).unwrap_err();
        assert!(
            matches!(&err, VcError::InvalidIr(s) if s.contains("local")),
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
    let post_result = |p: &Program| {
        let vc = generate(p, &p.specs[0]).unwrap();
        let post = vc.obligations.last().unwrap().predicate;
        let result = vc.terms[post.0 as usize].args[1];
        vc.terms[result.0 as usize].clone()
    };
    let inline = post_result(&p);
    assert!(matches!(inline.op, TermOp::Var(_)));
    p.specs[0].opaque.push("Quotient".into());
    assert_eq!(post_result(&p), inline);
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
    let p: Program = serde_json::from_value(wire.clone()).unwrap();
    generate(&p, &p.specs[0]).unwrap();
    wire["specs"][0]["harness"] = 1.into();
    let p: Program = serde_json::from_value(wire).unwrap();
    assert!(
        matches!(generate(&p, &p.specs[0]), Err(VcError::Unsupported(s)) if s.contains("depth 12"))
    );
}

#[test]
fn later_assumption_cannot_hide_an_earlier_trap() {
    let mut program: Program = serde_json::from_str(QUOTIENT).unwrap();
    let spec = &program.specs[2];
    let body = &mut program.funcs[spec.harness.0 as usize].body;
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
    let vc = generate(&program, spec).unwrap();
    let term = &vc.terms[vc.assumptions.last().unwrap().term.0 as usize];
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
    let program: Program = serde_json::from_value(wire).unwrap();
    let err = generate(&program, &program.specs[0]).unwrap_err();
    assert!(
        matches!(err, VcError::InvalidIr(ref msg) if msg.contains("finished without returning")),
        "{err}"
    );
}
