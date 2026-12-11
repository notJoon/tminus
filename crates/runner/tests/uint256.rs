use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use std::time::Duration;
use vcgen::ir::{Program, TrapKind};
use vcgen::{ObligationKind, generate};

#[test]
fn verifies_uint_not_and_matches_source_obligations() {
    let program: Program = serde_json::from_str(include_str!(
        "../../../testdata/uint256/not.program.golden.json"
    ))
    .unwrap();
    assert_eq!(program.specs.len(), 2);
    for (spec, (name, want)) in program.specs.iter().zip([
        ("U256_BIT_Not", Verdict::Unsat),
        ("U256_BIT_Not_wrong", Verdict::Sat),
    ]) {
        assert_eq!(spec.id, name);
        let vc = generate(&program, spec).unwrap();
        // go2smt-baseline/pr6608_uint256/results.json records four indexed reads and four writes.
        let mut counts = [0, 0];
        for ob in &vc.obligations {
            let i = match ob.kind {
                ObligationKind::Trap(TrapKind::NilDeref) => 0,
                ObligationKind::Trap(TrapKind::Bounds) => 1,
                ObligationKind::Postcondition => continue,
                _ => panic!("unexpected obligation"),
            };
            counts[i] += 1;
            let span = ob.origin.span.unwrap();
            assert_eq!(
                program.files[span.file.0 as usize].path,
                "examples/gno.land/p/gnoswap/uint256/v1/bitwise.gno"
            );
            assert_eq!(span.line, 46);
        }
        assert_eq!(counts, [8, 8]);
        let query = encode(
            &vc,
            EncoderConfig {
                use_bounds: false,
                check_safety: spec.check_safety,
            },
        )
        .unwrap();
        assert_eq!(
            run(&query, spec.expect, Duration::from_secs(5)).verdict,
            want
        );
    }
}
