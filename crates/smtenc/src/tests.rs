use num_bigint::BigInt;
use tminus_ir::ir::{BindRole, FuncId, StmtId, TrapKind};
use tminus_ir::term::{TermId, TermOp, TermTable, Ty};
use tminus_ir::{
    Obligation, ObligationId, ObligationKind, Origin, RawBind, RawId, RawSmt,
    VerificationConditions,
};

use crate::arith::format_bigint;
use crate::{EncodeError, EncoderConfig, SmtQuery, encode};

const I64: Ty = int_ty(64, true);

const fn int_ty(bits: u16, signed: bool) -> Ty {
    Ty::Int { bits, signed }
}

fn origin() -> Origin {
    Origin {
        func: FuncId(0),
        stmt: StmtId(0),
        span: None,
        spec: None,
    }
}

struct TestVc {
    vc: VerificationConditions,
    guard: TermId,
}

impl TestVc {
    fn new() -> Self {
        let mut terms = TermTable::new();
        let guard = terms.intern(TermOp::Bool(true), Ty::Bool, []);
        Self {
            vc: VerificationConditions {
                private_inputs: Default::default(),
                spec: "test".into(),
                terms,
                obligations: vec![],
                smt_defs: vec![],
                model_values: vec![],
                replay: None,
                assumptions: vec![],
                raws: vec![],
                call_assumptions: vec![],
                applied_contracts: Default::default(),
            },
            guard,
        }
    }

    fn term(&mut self, op: TermOp, ty: Ty, args: impl Into<Vec<TermId>>) -> TermId {
        self.vc.terms.intern(op, ty, args)
    }

    fn int(&mut self, v: i64) -> TermId {
        self.term(TermOp::Int(BigInt::from(v)), I64, [])
    }

    fn var(&mut self, name: &str, ty: Ty) -> TermId {
        self.term(TermOp::Var(name.into()), ty, [])
    }

    fn post(&mut self, predicate: TermId) {
        self.vc.obligations.push(Obligation {
            reason: None,
            kind: ObligationKind::Postcondition,
            guard: self.guard,
            predicate,
            origin: origin(),
        });
    }

    fn post_eq(&mut self, a: TermId, b: TermId) {
        let eq = self.term(TermOp::Eq, Ty::Bool, [a, b]);
        self.post(eq);
    }

    fn raw_post(&mut self, text: &str, binds: &[(&str, BindRole)], args: impl Into<Vec<TermId>>) {
        let id = RawId(self.vc.raws.len() as u32);
        self.vc.raws.push(RawSmt {
            text: text.into(),
            binds: binds
                .iter()
                .map(|&(name, role)| RawBind {
                    ty: None,
                    name: name.into(),
                    role,
                    referenced: true,
                })
                .collect(),
            origin: origin(),
        });
        let pred = self.term(TermOp::Raw(id), Ty::Bool, args);
        self.post(pred);
    }

    fn encode(&self) -> Result<SmtQuery, EncodeError> {
        encode(&self.vc, EncoderConfig::default())
    }
}

fn solve(q: &SmtQuery, extra: &str) -> z3::SatResult {
    let solver = z3::Solver::new_for_logic("ALL").unwrap();
    solver
        .load_smtlib2(format!("(set-logic ALL)\n{}{extra}{}", q.body, q.goal))
        .unwrap();
    solver.check()
}

#[test]
fn apply_rejects_conflicting_signatures() {
    for (args, result) in [
        (vec![], Ty::Bool),
        (vec![TermId(1)], Ty::Bool),
        (vec![TermId(0)], I64),
    ] {
        let mut t = TestVc::new();
        t.int(1);
        let f = TermOp::Apply("f".into());
        let first = t.term(f.clone(), Ty::Bool, [t.guard]);
        let second = t.term(f, result, args);
        t.post(first);
        t.post_eq(second, second);
        let reason = t.encode().unwrap_err().to_string();
        assert!(reason.contains("term 3") && reason.contains("conflicting signature for f"));
    }
}

#[test]
fn comparisons_require_ordered_operands() {
    for op in [TermOp::Lt, TermOp::Le] {
        for ty in [Ty::Str, Ty::Sort("Bytes32".into())] {
            let mut t = TestVc::new();
            let (n, other) = (t.int(1), t.var("x", ty));
            let pred = t.term(op.clone(), Ty::Bool, [n, other]);
            t.post(pred);
            let reason = t.encode().unwrap_err().to_string();
            assert!(reason.contains("term 3") && reason.contains("requires integer operands"));
        }
    }
}

#[test]
fn generated_names_avoid_raw_bindings() {
    let mut t = TestVc::new();
    let lit = t.term(TermOp::StringLiteral("61".into()), Ty::Str, []);
    let eq = t.term(TermOp::Eq, Ty::Bool, [lit, lit]);
    t.raw_post(
        "(and $lit_1 $term_2)",
        &[("$lit_1", BindRole::Post), ("$term_2", BindRole::Post)],
        [eq, eq],
    );
    let body = t.encode().unwrap().body;
    assert!(!body.contains("(declare-const $lit_1 Str)"), "{body}");
    assert_eq!(body.matches("(define-fun $term_2 ").count(), 1, "{body}");
}

#[test]
fn witnesses_keep_inputs_and_only_their_own_claim_values() {
    use tminus_ir::{ModelValue, WitnessScope};

    let mut t = TestVc::new();
    t.post(t.guard);
    t.post(t.guard);
    for (name, scope) in [
        ("claim", WitnessScope::Claim(1)),
        ("input", WitnessScope::Input),
    ] {
        let term = t.var(name, Ty::Bool);
        t.vc.model_values.push(ModelValue {
            name: name.into(),
            scope,
            term,
            active: t.guard,
            ty: tminus_ir::ir::TypeId(0),
        });
    }
    let query = t.encode().unwrap();
    let names = |i: usize| {
        query.witnesses[i]
            .values
            .iter()
            .map(|v| v.name.as_str())
            .collect::<Vec<_>>()
    };
    assert_eq!(names(0), ["input"]);
    assert_eq!(names(1), ["claim", "input"]);
}

#[test]
fn model_binding_visibility_uses_roles() {
    let mut t = TestVc::new();
    let snapshot = t.var("snapshot", Ty::Str);
    let literal = t.term(TermOp::StringLiteral("61".into()), Ty::Str, []);
    t.raw_post(
        "(= $str_snapshot user_literal)",
        &[
            ("$str_snapshot", BindRole::Snapshot),
            ("user_literal", BindRole::Literal),
        ],
        [snapshot, literal],
    );
    let values = &t.encode().unwrap().witnesses[0].values;
    assert_eq!(values.len(), 1);
    assert_eq!(values[0].name, "$str_snapshot");
}

#[test]
fn conflicting_raw_bindings_in_same_harness_return_error() {
    let mut t = TestVc::new();
    let (one, two) = (t.int(1), t.int(2));
    t.raw_post("(= post_r 1)", &[("post_r", BindRole::Post)], [one]);
    t.raw_post("(= post_r 2)", &[("post_r", BindRole::Post)], [two]);
    assert_eq!(
        t.encode().unwrap_err(),
        EncodeError::ConflictingBinding {
            name: "post_r".into()
        }
    );
}

#[test]
fn signed_64_bit_arithmetic_wraps_and_quo_truncates_toward_zero() {
    for (op, lhs, rhs, expected) in [
        (TermOp::Sub, i64::MIN, 1, i64::MAX),
        (TermOp::Quo, -7, 2, -3),
        (TermOp::Quo, 7, -2, -3),
        (TermOp::Quo, -7, -2, 3),
        (TermOp::Quo, i64::MIN, -1, i64::MIN),
    ] {
        let mut t = TestVc::new();
        let (a, b, want) = (t.int(lhs), t.int(rhs), t.int(expected));
        let res = t.term(op, I64, [a, b]);
        t.post_eq(res, want);
        let q = t.encode().unwrap();
        assert_eq!(q.logic, "ALL");
        assert_eq!(solve(&q, ""), z3::SatResult::Unsat);
    }
}

#[test]
fn zero_bit_results_preserve_operand_sort_checks() {
    let mut cfg = z3::Config::new();
    cfg.set_param_value("smtlib2_compliant", "true");
    z3::with_z3_config(&cfg, || {
        for (op, count) in [(TermOp::BitAnd, 0), (TermOp::Shl, 8), (TermOp::Shr, 9)] {
            let mut t = TestVc::new();
            let (rhs, zero) = (t.int(count), t.int(0));
            let res = t.term(op, int_ty(8, false), [t.guard, rhs]);
            t.post_eq(res, zero);
            let q = t.encode().unwrap();
            let solver = z3::Solver::new_for_logic("ALL").unwrap();
            assert!(
                solver
                    .load_smtlib2(format!("(set-logic ALL)\n{}{}", q.body, q.goal))
                    .is_err()
            );
        }
    });
}

#[test]
fn constant_bit_ops_match_fixed_width_words() {
    use TermOp::{BitAnd, Shl, Shr};
    let u8_ty = int_ty(8, false);
    for (op, bits, signed, x, rhs, rhs_ty, want) in [
        (Shl, 8, false, 0x181i128, 1i128, Ty::MathInt, 2i128),
        (Shl, 8, true, 0x7f, 1, Ty::MathInt, -2),
        (Shl, 8, true, 0xff, 0, Ty::MathInt, -1),
        (Shl, 8, false, 1, 8, Ty::MathInt, 0),
        (Shl, 64, false, 1, 1 << 100, Ty::MathInt, 0),
        (Shr, 8, true, 0xfd, 1, Ty::MathInt, -2),
        (Shr, 8, true, -129, 7, Ty::MathInt, 0),
        (Shr, 8, true, 0x80, 1 << 100, Ty::MathInt, -1),
        (Shr, 8, false, -1, 0, Ty::MathInt, 255),
        (Shr, 64, false, -1, 63, Ty::MathInt, 1),
        (Shr, 64, false, -1, 64, Ty::MathInt, 0),
        (Shr, 8, false, 0xfe, 257, u8_ty.clone(), 127),
        (BitAnd, 8, true, -34, 15, Ty::MathInt, 14),
        (BitAnd, 8, true, 0xff, -1, Ty::MathInt, -1),
        (BitAnd, 64, false, -1, -1, u8_ty, 255),
        (BitAnd, 64, false, -1, 0, Ty::MathInt, 0),
    ] {
        let ty = int_ty(bits, signed);
        let mut t = TestVc::new();
        let value = t.var("x", ty.clone());
        let constant = t.term(TermOp::Int(rhs.into()), rhs_ty, []);
        let expected = t.term(TermOp::Int(want.into()), ty.clone(), []);
        let mut orders = vec![[value, constant]];
        if op == BitAnd {
            orders.push([constant, value]);
        }
        for args in orders {
            let res = t.term(op.clone(), ty.clone(), args);
            t.post_eq(res, expected);
        }
        let q = t.encode().unwrap();
        assert!(!q.body.contains("int2bv"), "{}", q.body);
        let input = format_bigint(&x.into());
        assert_eq!(
            solve(&q, &format!("(assert (= x {input}))\n")),
            z3::SatResult::Unsat
        );
    }
}

#[test]
fn high_bit_of_bitwise_expression_matches_bitvectors() {
    for (signed, xor_width) in [(false, 4), (true, 4), (false, 3)] {
        let mut t = TestVc::new();
        let word = int_ty(4, signed);
        let [x, y, z] = ["x", "y", "z"].map(|n| t.var(n, word.clone()));
        let not_x = t.term(TermOp::BitNot, word.clone(), [x]);
        let left = t.term(TermOp::BitAnd, word.clone(), [not_x, y]);
        let xor = t.term(TermOp::BitXor, int_ty(xor_width, false), [x, y]);
        let right = t.term(TermOp::BitAndNot, word.clone(), [xor, z]);
        let merged = t.term(TermOp::BitOr, word.clone(), [left, right]);
        let shift = t.int(3);
        let high = t.term(TermOp::Shr, word, [merged, shift]);
        let xor_smt = if xor_width == 4 {
            "(bvxor a b)"
        } else {
            "(bvand (bvxor a b) #x7)"
        };
        let set = if signed { "(- 1)" } else { "1" };
        t.raw_post(
            &format!(
                "(let ((a ((_ int2bv 4) x)) (b ((_ int2bv 4) y)) (c ((_ int2bv 4) z)))
                (let ((v (bvor (bvand (bvnot a) b) (bvand {xor_smt} (bvnot c)))))
                    (= result (ite (= ((_ extract 3 3) v) #b1) {set} 0))))"
            ),
            &[("result", BindRole::Post)],
            [high],
        );
        let q = t.encode().unwrap();
        assert!(q.body.contains("(ite (or (and (not "));
        assert_eq!(solve(&q, ""), z3::SatResult::Unsat);
    }
}

#[test]
fn or_of_shifted_words_matches_bitvectors() {
    for (left, right, signed, swap, disjoint) in [
        (2, 2, false, false, true),
        (3, 2, false, true, true),
        (1, 2, false, false, false),
        (2, 2, true, true, false),
    ] {
        let mut t = TestVc::new();
        let ty = int_ty(4, signed);
        let [x, y] = ["x", "y"].map(|n| t.var(n, ty.clone()));
        let (k, r) = (t.int(left), t.int(right));
        let hi = t.term(TermOp::Shl, ty.clone(), [x, k]);
        let lo = t.term(TermOp::Shr, ty.clone(), [y, r]);
        let res = t.term(TermOp::BitOr, ty, if swap { [lo, hi] } else { [hi, lo] });
        let shr = if signed { "bvashr" } else { "bvlshr" };
        let want = if signed {
            "(ite (< u 8) u (- u 16))"
        } else {
            "u"
        };
        t.raw_post(
            &format!(
                "(let ((v (bvor (bvshl ((_ int2bv 4) x) (_ bv{left} 4)) ({shr} ((_ int2bv 4) y) (_ bv{right} 4)))))
                (let ((u (bv2nat v))) (= result {want})))"
            ),
            &[("result", BindRole::Post)],
            [res],
        );
        let q = t.encode().unwrap();
        assert_eq!(q.body.contains("(bv2nat (bvor"), !disjoint);
        assert_eq!(solve(&q, ""), z3::SatResult::Unsat);
    }
}

#[test]
fn shifted_digit_or_agrees_with_word_or_for_all_four_bit_inputs() {
    for (signed, base, swap, shift_bits) in [
        (true, -3, false, 4),
        (true, 7, true, 4),
        (false, 14, true, 4),
        (true, 7, false, 8),
    ] {
        let mut t = TestVc::new();
        let (word, shift_word) = (int_ty(4, signed), int_ty(shift_bits, signed));
        let (h, x) = (t.var("h", shift_word.clone()), t.var("x", word.clone()));
        let (k, bias_term) = (t.int(2), t.int(base));
        let hi = t.term(TermOp::Shl, shift_word, [h, k]);
        let lo = t.term(TermOp::Sub, word.clone(), [x, bias_term]);
        let packed = t.term(TermOp::BitOr, word, if swap { [lo, hi] } else { [hi, lo] });
        let bias = format_bigint(&base.into());
        let want = if signed {
            "(ite (< u 8) u (- u 16))"
        } else {
            "u"
        };
        t.raw_post(
            &format!(
                "(let ((u (bv2nat (bvor (bvshl ((_ int2bv 4) h) #x2) (bvsub ((_ int2bv 4) x) ((_ int2bv 4) {bias})))))) (= packed {want}))"
            ),
            &[("packed", BindRole::Post)],
            [packed],
        );
        let q = t.encode().unwrap();
        assert_eq!(q.body.contains("(let ((lo (- x"), shift_bits == 4);
        let (min, max) = if signed { ("(- 8)", 7) } else { ("0", 15) };
        let bounds = format!("(assert (and (<= {min} h {max}) (<= {min} x {max})))\n");
        assert_eq!(solve(&q, &bounds), z3::SatResult::Unsat);
    }
}

#[test]
fn nested_shifted_digits_encode_the_previous_value_once() {
    let mut t = TestVc::new();
    let (x, one) = (t.var("x", I64), t.int(1));
    let hi = t.term(TermOp::Shl, I64, [x, one]);
    let mut value = x;
    for _ in 0..12 {
        let lo = t.term(TermOp::Sub, I64, [value, one]);
        value = t.term(TermOp::BitOr, I64, [hi, lo]);
    }
    t.post_eq(value, one);
    assert_eq!(
        t.encode().unwrap().body.matches("(let ((lo (- x").count(),
        12
    );
}

#[test]
fn shared_branch_results_grow_linearly() {
    let mut t = TestVc::new();
    let (cond, one) = (t.var("c", Ty::Bool), t.int(1));
    let mut value = one;
    for _ in 0..12 {
        let inc = t.term(TermOp::Add, I64, [value, one]);
        value = t.term(TermOp::Ite, I64, [cond, inc, value]);
    }
    t.post_eq(value, one);
    assert_eq!(t.encode().unwrap().body.matches("(ite ").count(), 12);
}

#[test]
fn nested_quotients_and_remainders_encode_each_operand_once() {
    for op in [TermOp::Quo, TermOp::Rem] {
        let mut t = TestVc::new();
        let vars = ["arg_x", "arg_y", "arg_z", "arg_w"].map(|n| t.var(n, I64));
        let res = vars[1..]
            .iter()
            .fold(vars[0], |lhs, &rhs| t.term(op.clone(), I64, [lhs, rhs]));
        let zero = t.int(0);
        t.post_eq(res, zero);
        let assertions: String = t
            .encode()
            .unwrap()
            .body
            .lines()
            .filter(|line| line.starts_with("(assert "))
            .collect();
        for name in ["arg_x", "arg_y", "arg_z", "arg_w"] {
            assert_eq!(assertions.matches(name).count(), 1, "{name}");
        }
    }
}

#[test]
fn check_safety_false_excludes_trap_obligations_from_query() {
    let mut t = TestVc::new();
    let t_false = t.term(TermOp::Bool(false), Ty::Bool, []);
    t.vc.obligations = [
        (ObligationKind::Trap(TrapKind::DivZero), t_false),
        (ObligationKind::Postcondition, t.guard),
        (ObligationKind::LoopExhaustion, t_false),
    ]
    .into_iter()
    .map(|(kind, predicate)| Obligation {
        reason: None,
        kind,
        guard: t.guard,
        predicate,
        origin: origin(),
    })
    .collect();
    let cfg = EncoderConfig {
        check_safety: false,
    };
    let q = encode(&t.vc, cfg).unwrap();
    let ids: Vec<_> = q.witnesses.iter().map(|w| w.obligation).collect();
    assert_eq!(ids, vec![ObligationId(1), ObligationId(2)]);
}

#[test]
fn nested_symbolic_bit_ops_stay_in_bitvectors() {
    let u64_ty = Ty::Int {
        bits: 64,
        signed: false,
    };
    let u8_ty = Ty::Int {
        bits: 8,
        signed: false,
    };
    let mut t = TestVc::new();
    let x = t.var("x", u64_ty.clone());
    let i = t.var("i", u8_ty.clone());
    let j = t.var("j", u8_ty);
    let one = t.term(TermOp::Int(1.into()), u64_ty.clone(), []);
    let mask_i = t.term(TermOp::Shl, u64_ty.clone(), [one, i]);
    let mask_j = t.term(TermOp::Shl, u64_ty.clone(), [one, j]);
    let set_i = t.term(TermOp::BitOr, u64_ty.clone(), [x, mask_i]);
    let lhs = t.term(TermOp::BitAnd, u64_ty.clone(), [set_i, mask_j]);
    let rhs = t.term(TermOp::BitAnd, u64_ty, [x, mask_j]);
    t.post_eq(lhs, rhs);
    let q = t.encode().unwrap();
    // Witness equality compares both sides directly in BitVec without bv2nat round-trips.
    let witness_line = q
        .body
        .lines()
        .find(|l| l.contains("$witness.0"))
        .expect("witness assertion");
    assert!(
        !witness_line.contains("bv2nat"),
        "expected pure BV comparison without bv2nat, got:\n{witness_line}"
    );
}

#[test]
fn empty_query_logic_is_unspecified() {
    let mut query = TestVc::new().encode().unwrap();
    query.logic.clear();
    assert_eq!(query.logic(), None);
}

#[test]
fn violation_goal_narrows_to_selected_witnesses() {
    let mut t = TestVc::new();
    let x = t.var("x", I64);
    let zero = t.int(0);
    let one = t.int(1);
    t.post_eq(x, zero);
    t.post_eq(x, one);
    let q = t.encode().unwrap();
    let p0 = q.probe(q.witnesses[0].holds).unwrap().to_owned();
    let p1 = q.probe(q.witnesses[1].holds).unwrap().to_owned();
    assert_eq!(q.goal, format!("(assert (not (and {p0} {p1})))\n"));

    assert_eq!(
        crate::violation_goal(q.witnesses[1..].iter(), &q.probes),
        format!("(assert (not {p1}))\n")
    );
}

#[test]
fn malformed_string_literal_hex_and_bv_arity_return_invalid_vc() {
    for bad_hex in ["abc", "zz", "6A"] {
        let mut t = TestVc::new();
        let s = t.term(TermOp::StringLiteral(bad_hex.into()), Ty::Str, []);
        t.post_eq(s, s);
        assert!(matches!(t.encode(), Err(EncodeError::InvalidVc(_))));
    }

    let mut t = TestVc::new();
    let x = t.var("x", I64);
    let bad = t.term(TermOp::BitXor, I64, [x]);
    t.post_eq(bad, x);
    assert!(matches!(t.encode(), Err(EncodeError::InvalidVc(_))));
}

#[test]
fn string_literals_require_a_string_type_and_no_arguments() {
    for (ty, args) in [(Ty::Bool, vec![]), (Ty::Str, vec![TermId(0)])] {
        let mut t = TestVc::new();
        let s = t.term(TermOp::StringLiteral("6a".into()), ty, args);
        t.post_eq(s, s);
        assert!(matches!(t.encode(), Err(EncodeError::InvalidVc(_))));
    }
}

#[test]
fn concat_renders_empty_and_binary_string_literals_in_byte_order() {
    let mut t = TestVc::new();
    let empty = t.term(TermOp::StringLiteral("".into()), Ty::Str, []);
    let bytes = t.term(TermOp::StringLiteral("006aff".into()), Ty::Str, []);
    let concat = t.term(TermOp::StringConcat, Ty::Str, [empty, bytes]);
    t.post_eq(concat, bytes);
    let q = t.encode().unwrap();
    assert!(q.body.contains(&format!(
        "(assert (= $lit_{} (as seq.empty Str)))\n",
        empty.0
    )));
    assert!(q.body.contains(&format!(
        "(assert (= $lit_{} (seq.++ (as seq.empty Str) (seq.unit #x00) (seq.unit #x6a) (seq.unit #xff))))\n",
        bytes.0
    )));
}
