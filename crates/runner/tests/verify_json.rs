use std::{fs, path::Path, process::Command};
#[test]
fn quotient_json() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = std::env::temp_dir().join(format!("verify-json-{}.json", std::process::id()));
    let out = Command::new(env!("CARGO_BIN_EXE_tminus-verify"))
        .current_dir(root)
        .args(["--timeout", "5", "--json"])
        .arg(&path)
        .args([
            "testdata/quotient/quotient.program.golden.json",
            "testdata/exchange/exchange.program.golden.json",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    fs::remove_file(path).unwrap();
    assert_eq!(rows.len(), 8);
    let row = &rows[3];
    assert_eq!(row["id"], "Quotient_d0_unchecked");
    assert_eq!(row["expect"], "unsat");
    assert_eq!(row["verdict"], "unsat");
    assert_eq!(row["check_safety"], false);
    assert!(row["elapsed_ms"].is_u64());
    assert!(row["obligations"].as_array().unwrap().contains(&serde_json::json!({"kind":"div_zero","path":"testdata/quotient/quotient.go","line":6,"col":9,"included":false})));
}
