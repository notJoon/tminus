use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use std::{path::Path, process::Command, time::Duration};
use vcgen::{ObligationKind, generate, ir::Program, ir::TrapKind, term::TermOp};

#[test]
fn controlflow_verdicts() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let output = Command::new("go")
        .args([
            "run",
            "./cmd/tminus-lower",
            "-spec",
            "testdata/controlflow/controlflow.spec.json",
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
    assert_eq!(p.specs.len(), 26);
    for s in &p.specs {
        let vc = generate(&p, s).unwrap();
        if s.id == "Branch_correct" {
            let trap = vc
                .obligations
                .iter()
                .find(|o| o.kind == ObligationKind::Trap(TrapKind::DivZero))
                .unwrap();
            assert_eq!(vc.terms[trap.guard.0 as usize].op, TermOp::Le);
        }
        let query = encode(
            &vc,
            EncoderConfig {
                use_bounds: false,
                check_safety: s.check_safety,
            },
        )
        .unwrap();
        let want = if s.id.ends_with("_wrong") || s.id == "Eager_zero" {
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
