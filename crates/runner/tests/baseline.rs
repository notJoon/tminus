//! Replays the local go2smt baseline (gitignored, see go2smt-baseline/README.md)
//! through libz3 and the Z3 CLI. Run with `mise run baseline`.

use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use flate2::read::GzDecoder;
use runner::{CliScript, Verdict, Z3_PARAMS, check_body, split_cli_script};
use serde_json::Value;
use vcgen::ir::Expect;

fn baseline_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../go2smt-baseline")
}

fn read_json(path: &Path) -> Value {
    let raw = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    serde_json::from_str(&raw).unwrap_or_else(|e| panic!("failed to parse {}: {e}", path.display()))
}

fn read_smt2_gz(path: &Path) -> String {
    let file =
        fs::File::open(path).unwrap_or_else(|e| panic!("failed to open {}: {e}", path.display()));
    let mut out = String::new();
    GzDecoder::new(file)
        .read_to_string(&mut out)
        .unwrap_or_else(|e| panic!("failed to decompress {}: {e}", path.display()));
    out
}

/// "5.1.0" from "Z3 version 5.1.0 - 64 bit".
fn version_token(raw: &str) -> &str {
    raw.strip_prefix("Z3 version ")
        .and_then(|rest| rest.split_whitespace().next())
        .unwrap_or_else(|| panic!("unexpected Z3 version string: {raw:?}"))
}

/// Maps a definite verdict to the sat/unsat vocabulary of results.json.
fn definite(verdict: &Verdict) -> Option<Expect> {
    match verdict {
        Verdict::Sat => Some(Expect::Sat),
        Verdict::Unsat => Some(Expect::Unsat),
        _ => None,
    }
}

fn parse_expect(s: &str) -> Result<Expect, String> {
    serde_json::from_value(Value::from(s)).map_err(|_| format!("non-definite status {s:?}"))
}

/// Runs the CLI like the Go runner: exactly one status token and a clean exit.
fn run_cli(z3_bin: &str, args: &[String], script: &str) -> Result<Expect, String> {
    let mut child = Command::new(z3_bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed to spawn {z3_bin}: {e}"));

    let mut stdin = child.stdin.take().expect("piped stdin");
    let output = std::thread::scope(|s| {
        let writer = s.spawn(move || stdin.write_all(script.as_bytes()));
        let out = child.wait_with_output().expect("wait for z3");
        writer
            .join()
            .expect("stdin writer")
            .expect("write z3 stdin");
        out
    });

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let lines: Vec<&str> = stdout
        .lines()
        .chain(stderr.lines())
        .map(str::trim)
        // Ignore "success" responses emitted when
        // smtlib2_compliant enables print-success.
        .filter(|l| !l.is_empty() && *l != "success")
        .collect();

    match lines.as_slice() {
        [status] if output.status.success() => parse_expect(status),
        _ => Err(format!("exit {}: {lines:?}", output.status)),
    }
}

#[test]
#[ignore = "needs the local go2smt-baseline data and the Z3 CLI"]
fn all_baseline_suites_match_results_and_cli() {
    let root = baseline_dir();
    let manifest = read_json(&root.join("manifest.json"));
    let expected_version = version_token(manifest["z3"].as_str().expect("manifest z3"));

    let lib_full = z3::full_version();
    assert_eq!(
        lib_full.split_whitespace().next(),
        Some(format!("{expected_version}.0").as_str()),
        "linked libz3 {lib_full:?} does not match manifest {expected_version}"
    );

    let z3_bin = std::env::var("Z3_BIN").unwrap_or_else(|_| "z3".into());
    let cli_version = Command::new(&z3_bin)
        .arg("--version")
        .output()
        .unwrap_or_else(|e| panic!("failed to run {z3_bin} --version: {e}"));
    let cli_version = String::from_utf8_lossy(&cli_version.stdout);
    assert_eq!(
        version_token(cli_version.trim()),
        expected_version,
        "Z3 CLI does not match manifest"
    );

    let manifest_args: Vec<String> = manifest["z3_args"]
        .as_array()
        .expect("manifest z3_args")
        .iter()
        .map(|v| v.as_str().expect("z3_args entry").to_string())
        .collect();
    let timeout = manifest_args
        .iter()
        .find_map(|a| a.strip_prefix("-T:"))
        .map_or(Duration::from_secs(60), |s| {
            Duration::from_secs(s.parse().expect("-T seconds"))
        });

    // Same solver parameters as the runner, so both sides see one configuration.
    let mut cli_args = manifest_args.clone();
    cli_args.extend(Z3_PARAMS.iter().map(|(k, v)| format!("{k}={v}")));

    let mut expected_total = 0;
    let mut total = 0;
    let mut mismatches = Vec::new();
    let (mut cli_time, mut lib_time) = (Duration::ZERO, Duration::ZERO);
    println!(
        "{:<66} {:<6} {:<10} {:<10} {:>9} {:>9}",
        "id", "base", "cli", "libz3", "cli_ms", "libz3_ms"
    );

    for suite in manifest["suites"].as_array().expect("manifest suites") {
        let name = suite["name"].as_str().expect("suite name");
        expected_total += suite["count"].as_u64().expect("suite count") as usize;
        let dir = root.join(name);
        for row in read_json(&dir.join("results.json"))
            .as_array()
            .expect("results array")
        {
            total += 1;
            let id = row["id"].as_str().expect("row id");
            let base = parse_expect(row["actual"].as_str().expect("row actual"))
                .unwrap_or_else(|e| panic!("{name}/{id}: {e}"));
            let script = read_smt2_gz(&dir.join(format!("{id}.smt2.gz")));

            let start = Instant::now();
            let cli = run_cli(&z3_bin, &cli_args, &script);
            let cli_elapsed = start.elapsed();

            let start = Instant::now();
            let lib = split_cli_script(&script)
                .map(|CliScript { logic, body }| check_body(logic, body, timeout))
                .map_err(|e| e.to_string());
            let lib_elapsed = start.elapsed();
            cli_time += cli_elapsed;
            lib_time += lib_elapsed;

            println!(
                "{:<66} {:<6} {:<10} {:<10} {:>9.1} {:>9.1}",
                id,
                format!("{base:?}"),
                format!("{:?}", cli.as_ref().ok()),
                format!("{:?}", lib.as_ref().ok().and_then(definite)),
                cli_elapsed.as_secs_f64() * 1000.0,
                lib_elapsed.as_secs_f64() * 1000.0,
            );
            let lib_definite = lib.as_ref().ok().and_then(definite);
            if cli.as_ref().ok() != Some(&base) || lib_definite != Some(base) {
                mismatches.push(format!(
                    "{name}/{id}: base={base:?} cli={cli:?} libz3={lib:?}"
                ));
            }
        }
    }

    println!(
        "TOTAL ({total} queries): cli={:.2}s, libz3={:.2}s",
        cli_time.as_secs_f64(),
        lib_time.as_secs_f64()
    );
    assert_eq!(total, expected_total, "query count differs from manifest");
    assert!(
        mismatches.is_empty(),
        "{} mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}
