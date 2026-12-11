use std::process::Command;

#[test]
fn tminus_verify_fails_on_mismatch() {
    let bin = env!("CARGO_BIN_EXE_tminus-verify");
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
