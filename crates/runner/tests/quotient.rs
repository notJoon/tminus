use std::path::Path;
use std::process::Command;

use vcgen::ir::Program;

const GOLDEN: &str = include_str!("../../../testdata/quotient/quotient.program.golden.json");

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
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
    assert!(fallback_out.stderr.is_empty());
    assert!(
        String::from_utf8_lossy(&fallback_out.stdout).contains("div_zero missing/quotient.go:6:9")
    );
}
