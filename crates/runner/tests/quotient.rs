use std::path::Path;
use std::process::Command;
use std::time::Duration;

use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use vcgen::ir::{Program, TrapKind};
use vcgen::{ObligationId, ObligationKind, generate};

const GOLDEN: &str = include_str!("../../../testdata/quotient/quotient.program.golden.json");

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}

#[test]
fn verifies_quotient_golden_end_to_end() {
    let program: Program = serde_json::from_str(GOLDEN).unwrap();
    assert_eq!(program.specs.len(), 6);

    let timeout = Duration::from_secs(5);

    let expected = [
        ("Quotient_d3_is_4", Verdict::Unsat),
        ("Quotient_d3_is_5", Verdict::Sat),
        ("Quotient_d0_div_zero", Verdict::Sat),
        ("Quotient_d0_unchecked", Verdict::Unsat),
        ("Quotient_neg5_truncates", Verdict::Unsat),
        ("Quotient_unchecked_bounded", Verdict::Unsat),
    ];

    for (spec, &(want_id, ref want_verdict)) in program.specs.iter().zip(&expected) {
        assert_eq!(spec.id, want_id);
        let vc = generate(&program, spec).unwrap();
        let cfg = EncoderConfig {
            use_bounds: false,
            check_safety: spec.check_safety,
        };
        let query = encode(&vc, cfg).unwrap();
        let outcome = run(&query, spec.expect, timeout);
        assert_eq!(&outcome.verdict, want_verdict, "spec {want_id}");

        if spec.id == "Quotient_d0_div_zero" {
            assert_eq!(
                query.body,
                concat!(
                    "(declare-const $choose_0 Int)\n",
                    "(define-fun pre_d () Int $choose_0)\n",
                    "(define-fun post_r () Int (- (mod (+ (let ((a 12) (b $choose_0)) (ite (= (< a 0) (< b 0)) (div (abs a) (abs b)) (- (div (abs a) (abs b))))) 9223372036854775808) 18446744073709551616) 9223372036854775808))\n",
                    "(assert (and (<= (- 9223372036854775808) $choose_0) (<= $choose_0 9223372036854775807)))\n",
                    "(assert (= pre_d 0))\n",
                    "(assert (not (and (not (= $choose_0 0)) (=> (not (= $choose_0 0)) true))))\n",
                )
            );
            let div_zeros: Vec<_> = vc
                .obligations
                .iter()
                .enumerate()
                .filter(|(_, ob)| ob.kind == ObligationKind::Trap(TrapKind::DivZero))
                .collect();
            assert_eq!(div_zeros.len(), 1);
            let (trap_idx, trap_ob) = div_zeros[0];
            assert!(query.obligations.contains(&ObligationId(trap_idx as u32)));

            let span = trap_ob
                .origin
                .span
                .expect("div_zero obligation missing span");
            let file_path = repo_root().join(&program.files[span.file.0 as usize].path);
            let src = std::fs::read_to_string(file_path).unwrap();
            assert_eq!(&src[span.start as usize..span.end as usize], "12 / d");
        }

        if spec.id == "Quotient_d0_unchecked" {
            let div_zero_idx = vc
                .obligations
                .iter()
                .position(|ob| ob.kind == ObligationKind::Trap(TrapKind::DivZero))
                .expect("Trap(DivZero) must remain in generated VC");
            assert!(
                !query
                    .obligations
                    .contains(&ObligationId(div_zero_idx as u32)),
                "unchecked query must exclude Trap(DivZero)"
            );
        }
    }
}

#[test]
fn tminus_verify_rejects_empty_specs_and_prints_obligation_locations() {
    let bin = env!("CARGO_BIN_EXE_tminus-verify");

    let empty_prog = r#"{"version":1,"files":[],"types":[],"funcs":[{"name":"global_init","params":null,"results":null,"locals":null,"values":null,"labels":0,"body":null}],"globals":null,"global_init":0,"init_funcs":null,"specs":[]}"#;
    let empty_path =
        std::env::temp_dir().join(format!("tminus-verify-empty-{}.json", std::process::id()));
    std::fs::write(&empty_path, empty_prog).unwrap();
    let empty_out = Command::new(bin).arg(&empty_path).output().unwrap();
    assert!(String::from_utf8_lossy(&empty_out.stderr).contains("program contains no specs"));
    let mut duplicate: serde_json::Value = serde_json::from_str(GOLDEN).unwrap();
    duplicate["specs"][1]["id"] = duplicate["specs"][0]["id"].clone();
    std::fs::write(&empty_path, duplicate.to_string()).unwrap();
    let duplicate_out = Command::new(bin).arg(&empty_path).output().unwrap();
    assert_eq!(duplicate_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&duplicate_out.stderr)
            .contains("duplicate spec id Quotient_d3_is_4")
    );
    let _ = std::fs::remove_file(&empty_path);
    assert_eq!(empty_out.status.code(), Some(1));

    let golden_path = repo_root().join("testdata/quotient/quotient.program.golden.json");
    let ok = Command::new(bin)
        .current_dir(std::env::temp_dir())
        .arg("--source-root")
        .arg(repo_root())
        .arg(&golden_path)
        .output()
        .unwrap();
    assert!(
        ok.status.success(),
        "expected exit 0, got {}: {}",
        ok.status,
        String::from_utf8_lossy(&ok.stderr)
    );
    let stdout = String::from_utf8_lossy(&ok.stdout);
    for spec in &serde_json::from_str::<Program>(GOLDEN).unwrap().specs {
        let mut lines = stdout
            .lines()
            .skip_while(|line| line.split_whitespace().next() != Some(&spec.id));
        assert!(lines.next().is_some(), "missing row for {}", spec.id);
        let expected = if spec.check_safety {
            "  div_zero testdata/quotient/quotient.go:6:9"
        } else {
            "  div_zero testdata/quotient/quotient.go:6:9 (excluded)"
        };
        assert_eq!(lines.next(), Some(expected), "{}", spec.id);
    }

    let missing_src_prog = GOLDEN.replacen(
        "\"testdata/quotient/quotient.go\"",
        "\"missing/quotient.go\"",
        1,
    );
    let missing_path = std::env::temp_dir().join(format!(
        "tminus-verify-missing-src-{}.json",
        std::process::id()
    ));
    std::fs::write(&missing_path, missing_src_prog).unwrap();
    let fallback_out = Command::new(bin)
        .current_dir(repo_root())
        .arg(&missing_path)
        .output()
        .unwrap();
    let _ = std::fs::remove_file(&missing_path);
    assert!(fallback_out.status.success());
    let warnings = String::from_utf8_lossy(&fallback_out.stderr);
    assert_eq!(
        warnings
            .lines()
            .filter(|line| line.contains("missing/quotient.go"))
            .count(),
        1
    );
    let fallback_stdout = String::from_utf8_lossy(&fallback_out.stdout);
    assert!(
        fallback_stdout.contains("div_zero missing/quotient.go:171..177"),
        "expected byte-range fallback when source cannot be read:\n{fallback_stdout}"
    );
}
