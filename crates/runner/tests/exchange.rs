use std::process::Command;
use std::time::Duration;

use runner::{Verdict, run};
use smtenc::{EncoderConfig, encode};
use vcgen::generate;
use vcgen::ir::Program;

const EXCHANGE_GOLDEN_PATH: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../testdata/exchange/exchange.program.golden.json"
);

#[test]
fn verifies_exchange_golden_end_to_end() {
    let raw = include_str!("../../../testdata/exchange/exchange.program.golden.json");
    let program: Program = serde_json::from_str(raw).unwrap();
    assert_eq!(program.specs.len(), 2);

    let cfg = EncoderConfig {
        use_bounds: false,
        check_safety: true,
    };
    let timeout = Duration::from_secs(5);

    let vc_ok = generate(&program, &program.specs[0]).unwrap();
    let q_ok = encode(&vc_ok, cfg).unwrap();
    assert_eq!(
        q_ok.body,
        concat!(
            "(define-fun post_r () Int (- (mod (+ (- 9 2) 9223372036854775808) 18446744073709551616) 9223372036854775808))\n",
            "(assert (not (= post_r 7)))\n",
        )
    );
    let out_ok = run(&q_ok, program.specs[0].expect, timeout);
    assert_eq!(out_ok.spec, "Exchange_correct");
    assert_eq!(out_ok.verdict, Verdict::Unsat);

    let vc_bad = generate(&program, &program.specs[1]).unwrap();
    let q_bad = encode(&vc_bad, cfg).unwrap();
    let out_bad = run(&q_bad, program.specs[1].expect, timeout);
    assert_eq!(out_bad.spec, "Exchange_incorrect");
    assert_eq!(out_bad.verdict, Verdict::Sat);
}

#[test]
fn tminus_verify_cli_reports_pass_and_fails_on_mismatch() {
    let bin = env!("CARGO_BIN_EXE_tminus-verify");
    let ok = Command::new(bin)
        .arg(EXCHANGE_GOLDEN_PATH)
        .output()
        .unwrap();
    assert!(
        ok.status.success(),
        "expected exit 0, got {}: {}",
        ok.status,
        String::from_utf8_lossy(&ok.stderr)
    );
    let stdout = String::from_utf8_lossy(&ok.stdout);
    assert!(stdout.contains("Exchange_correct"));
    assert!(stdout.contains("Exchange_incorrect"));
    assert!(stdout.lines().skip(1).all(|line| line.ends_with("pass")));

    let flipped = include_str!("../../../testdata/exchange/exchange.program.golden.json").replacen(
        "\"expect\": \"sat\"",
        "\"expect\": \"unsat\"",
        1,
    );
    let tmp = std::env::temp_dir().join(format!(
        "tminus-verify-mismatch-{}.json",
        std::process::id()
    ));
    std::fs::write(&tmp, flipped).unwrap();
    let bad = Command::new(bin).arg(&tmp).output().unwrap();
    let _ = std::fs::remove_file(&tmp);
    assert_eq!(bad.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&bad.stdout)
            .lines()
            .skip(1)
            .any(|line| line.ends_with("fail"))
    );
}
