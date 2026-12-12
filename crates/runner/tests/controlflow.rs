use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use std::{path::Path, process::Command, time::Duration};
use vcgen::{ObligationKind, generate, ir::Program, ir::TrapKind, term::TermOp};

#[test]
fn controlflow_verdicts() {
    check_verdicts("controlflow", 26);
}

#[test]
fn calls_bits_verdicts() {
    check_verdicts("callsbits", 69);
}

#[test]
fn structs_verdicts() {
    check_verdicts("structs", 40);
}

fn check_verdicts(suite: &str, count: usize) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let output = Command::new("go")
        .args([
            "run",
            "./cmd/tminus-lower",
            "-spec",
            &format!("testdata/{suite}/{suite}.spec.json"),
        ])
        .current_dir(root)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let p: Program = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(p.specs.len(), count);
    for s in &p.specs {
        let vc = generate(&p, s).unwrap();
        if s.id == "Div_trap" {
            for (kind, want) in [
                (TrapKind::DivZero, Verdict::Sat),
                (TrapKind::Div64Overflow, Verdict::Unsat),
            ] {
                let mut single = generate(&p, s).unwrap();
                single
                    .obligations
                    .retain(|o| o.kind == ObligationKind::Trap(kind));
                assert_eq!(single.obligations.len(), 1);
                let query = encode(
                    &single,
                    EncoderConfig {
                        use_bounds: false,
                        check_safety: true,
                    },
                )
                .unwrap();
                assert_eq!(
                    run(&query, s.expect, Duration::from_secs(5)).verdict,
                    want,
                    "{kind:?}"
                );
            }
        }
        if s.id == "Branch_correct" {
            let trap = vc
                .obligations
                .iter()
                .find(|o| o.kind == ObligationKind::Trap(TrapKind::DivZero))
                .unwrap();
            assert_eq!(vc.terms[trap.guard.0 as usize].op, TermOp::Le);
        }
        if let Some((kind, callee)) = match s.id.as_str() {
            "NilRead_trap" => Some((TrapKind::NilDeref, "NilRead")),
            "Shift_trap" => Some((TrapKind::NegativeShift, "Shift")),
            "Add_trap" => Some((TrapKind::BitsCarry, "Add")),
            "Div_trap" => Some((TrapKind::DivZero, "Div")),
            "Div32_trap" => Some((TrapKind::Div64Overflow, "Div32")),
            _ => None,
        } {
            let ob = vc
                .obligations
                .iter()
                .find(|o| o.kind == ObligationKind::Trap(kind))
                .unwrap();
            assert_eq!(p.funcs[ob.origin.func.0 as usize].name, callee);
            let span = ob.origin.span.unwrap();
            assert_eq!(
                p.files[span.file.0 as usize].path,
                "internal/semantics/callsbits/calls.go"
            );
            assert!(span.line > 0 && span.col > 0);
        }
        let query = encode(
            &vc,
            EncoderConfig {
                use_bounds: false,
                check_safety: s.check_safety,
            },
        )
        .unwrap();
        let want = if s.id.ends_with("_wrong")
            || s.id == "Eager_zero"
            || s.id.ends_with("_trap")
            || s.id.starts_with("Conditional_exclude_")
        {
            Verdict::Sat
        } else {
            Verdict::Unsat
        };
        assert_eq!(
            run(&query, s.expect, Duration::from_secs(5)).verdict,
            want,
            "{}",
            s.id
        );
    }
}
