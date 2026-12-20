use crate::scan_playback::ScanTest;
use runner::report::PlaybackResult;
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use std::time::Duration;
use tminus_ir::ir::{Func, LocalDecl, Program, Spec, Stmt, TrapKind, Type};
use tminus_ir::{Obligation, ObligationKind};

struct TempFileGuard(PathBuf);

impl TempFileGuard {
    fn create(path: PathBuf) -> io::Result<(fs::File, Self)> {
        let mut options = fs::File::options();
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
        let file = options.write(true).create_new(true).open(&path)?;
        Ok((file, Self(path)))
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Everything native replay needs after the solver and IR have been released.
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Replay {
    /// Go call for a harness, or a description of the replayed obligation for a scan.
    call: String,
    panic_site: Option<(PathBuf, u32)>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    scan: Option<ScanTest>,
}

impl Replay {
    pub fn skip_reason(kind: ObligationKind) -> Option<&'static str> {
        match kind {
            ObligationKind::LoopExhaustion => Some("verification loop bound exceeded"),
            ObligationKind::Trap(trap) if !trap.panics() => Some(match trap {
                TrapKind::BitsCarry => {
                    "bits_carry violates a math/bits precondition; Go does not panic"
                }
                TrapKind::Unsupported => "unsupported construct; nothing to replay",
                _ => "Go does not panic; nothing to replay",
            }),
            _ => None,
        }
    }

    pub fn prepare(
        program: &Program,
        spec: &Spec,
        ob: &Obligation,
        model: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        if let Some(reason) = Self::skip_reason(ob.kind) {
            return Err(reason.into());
        }
        let func = program.func(spec.harness).map_err(|e| e.to_string())?;
        let args = build_go_args(program, func, model)?;
        Ok(Self {
            call: format!("{}({})", spec.id, args.join(", ")),
            panic_site: panic_site(program, ob),
            scan: None,
        })
    }

    pub fn scan(program: &Program, ob: &Obligation, call: String, test: ScanTest) -> Self {
        Self {
            call,
            panic_site: panic_site(program, ob),
            scan: Some(test),
        }
    }

    fn run(&self, pkg_dir: &Path, timeout: Duration) -> PlaybackResult {
        let (result, classify): (_, fn(&Self, bool, &str) -> PlaybackResult) =
            if let Some(scan) = &self.scan {
                let start = std::time::Instant::now();
                let (path, tests) = match scan_package(pkg_dir, timeout) {
                    Ok(pkg) => pkg,
                    Err(err) if err.kind() == io::ErrorKind::TimedOut => return timed_out(),
                    Err(err) => {
                        return PlaybackResult {
                            status: "error".into(),
                            detail: format!("go list: {err}"),
                        };
                    }
                };
                let import_path = (scan.package != "main").then_some(path.as_str());
                let files = |id: &str| {
                    // Existing test files would add initializers and TestMain that the scan never saw.
                    let mut files: Vec<_> = tests.iter().map(|name| (name.clone(), None)).collect();
                    files.extend(
                        scan_sources(scan, import_path, id)
                            .into_iter()
                            .map(|(name, source)| (name, Some(source))),
                    );
                    files
                };
                (
                    run_test(pkg_dir, files, timeout.saturating_sub(start.elapsed())),
                    Self::classify_scan,
                )
            } else {
                let Some(pkg_name) = detect_package_name(pkg_dir) else {
                    return PlaybackResult {
                        status: "error".into(),
                        detail: format!(
                            "could not determine Go package name in {}",
                            pkg_dir.display()
                        ),
                    };
                };
                let files = |id: &str| {
                    vec![(
                        format!("z_tminus_playback_{id}_test.go"),
                        Some(test_source(
                            &pkg_name,
                            &format!("TestTminusPlayback_{id}"),
                            &self.call,
                        )),
                    )]
                };
                (run_test(pkg_dir, files, timeout), Self::classify)
            };
        match result {
            Ok(output) => {
                let combined = format!(
                    "{}\n{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
                classify(self, output.status.success(), &combined)
            }
            Err(err) if err.kind() == io::ErrorKind::TimedOut => timed_out(),
            Err(err) => PlaybackResult {
                status: "error".into(),
                detail: format!("run playback test: {err}"),
            },
        }
    }

    /// Scans add evidence that the generated test ran and that the call returned or panicked.
    fn classify_scan(&self, success: bool, output: &str) -> PlaybackResult {
        if marker(output, "PLAYBACK_PANIC:").is_some() {
            return self.classify(success, output);
        }
        let reason = if let Some(reason) = marker(output, "PLAYBACK_EXIT:") {
            reason.to_owned()
        } else if output.contains("no tests to run") {
            "playback test did not run".into()
        } else if !success && output.contains("[build failed]") {
            let error = output
                .lines()
                .map(str::trim)
                .find(|line| !line.is_empty() && !line.starts_with('#'))
                .unwrap_or("go test failed");
            format!("build failed: {error}")
        } else {
            return self.classify(success, output);
        };
        PlaybackResult {
            status: "error".into(),
            detail: format!("{}: {reason}", self.call),
        }
    }

    fn classify(&self, success: bool, output: &str) -> PlaybackResult {
        let call = &self.call;
        let marker = |prefix| marker(output, prefix);
        if let Some(msg) = marker("PLAYBACK_PANIC:") {
            if let Some((file, line)) = marker("PLAYBACK_ASSUME: ").and_then(|s| s.rsplit_once(':'))
                && !self.panic_site.as_ref().is_some_and(|(path, expected)| {
                    Path::new(file).ends_with(path) && line.parse::<u32>().ok() == Some(*expected)
                })
            {
                return PlaybackResult {
                    status: "spurious".into(),
                    detail: format!("{call} violated tm.Assume ({msg})"),
                };
            }
            return PlaybackResult {
                status: "reproduced".into(),
                detail: format!("{call} -> {msg}"),
            };
        }
        if success {
            return PlaybackResult {
                status: "spurious".into(),
                detail: format!("{call} passed natively without panicking"),
            };
        }
        let first_err = output
            .lines()
            .map(str::trim)
            .find(|l| !l.is_empty())
            .unwrap_or("go test failed");
        PlaybackResult {
            status: "error".into(),
            detail: format!("{call}: {first_err}"),
        }
    }
}

fn panic_site(program: &Program, ob: &Obligation) -> Option<(PathBuf, u32)> {
    match (ob.kind, ob.origin.span) {
        (ObligationKind::Trap(TrapKind::Panic), Some(span)) => program
            .files
            .get(span.file.0 as usize)
            .map(|file| (PathBuf::from(&file.path), span.line)),
        _ => None,
    }
}

fn timed_out() -> PlaybackResult {
    PlaybackResult {
        status: "timeout".into(),
        detail: "playback timed out".into(),
    }
}

/// Message after the first occurrence of `prefix` in the test output.
fn marker<'o>(output: &'o str, prefix: &str) -> Option<&'o str> {
    output
        .lines()
        .find_map(|line| line.split_once(prefix).map(|(_, msg)| msg.trim()))
}

/// Import path and existing test files of a package, asked once per directory for the run.
fn scan_package(pkg_dir: &Path, timeout: Duration) -> io::Result<(String, Vec<String>)> {
    static PACKAGES: Mutex<BTreeMap<PathBuf, (String, Vec<String>)>> = Mutex::new(BTreeMap::new());
    if let Some(known) = PACKAGES.lock().unwrap().get(pkg_dir) {
        return Ok(known.clone());
    }
    let stdout = crate::process::checked_output(
        Command::new("go")
            .current_dir(pkg_dir)
            .args(["list", "-f", "{{.ImportPath}}{{range .TestGoFiles}}{{println}}{{.}}{{end}}{{range .XTestGoFiles}}{{println}}{{.}}{{end}}", "."]),
        &[],
        timeout,
    )?;
    let text = String::from_utf8_lossy(&stdout);
    let mut lines = text.lines();
    let path = lines
        .next()
        .filter(|path| !path.is_empty())
        .ok_or_else(|| io::Error::other("no import path"))?;
    let package = (
        path.to_owned(),
        lines.map(str::to_owned).collect::<Vec<_>>(),
    );
    PACKAGES
        .lock()
        .unwrap()
        .insert(pkg_dir.to_owned(), package.clone());
    Ok(package)
}

const RECOVER: &str = r#"defer func() {
		if r := recover(); r != nil {
			var pcs [8]uintptr
			frames := runtime.CallersFrames(pcs[:runtime.Callers(1, pcs[:])])
			for {
				frame, more := frames.Next()
				if !more { break }
				if frame.Function == "github.com/notJoon/tminus/tm.Assume" {
					caller, _ := frames.Next()
					t.Logf("PLAYBACK_ASSUME: %s:%d", caller.File, caller.Line)
					break
				}
			}
			t.Fatalf("PLAYBACK_PANIC: %v", r)
		} else if !returned {
			t.Fatalf("PLAYBACK_EXIT: the call neither returned nor panicked")
		}
	}()"#;

/// The bridge keeps packages imported by testing out of an import cycle.
fn scan_sources(scan: &ScanTest, import_path: Option<&str>, id: &str) -> Vec<(String, String)> {
    let imports = |extra: &[&str]| {
        let mut lines: Vec<String> = extra.iter().map(|path| format!("\t{path:?}")).collect();
        lines.extend(
            scan.imports
                .iter()
                .map(|(name, path)| format!("\t{name} {path:?}")),
        );
        if lines.is_empty() {
            String::new()
        } else {
            format!("import (\n{}\n)\n\n", lines.join("\n"))
        }
    };
    let setup = format!(
        "func TminusPlaybackSetup() func() {{\n\t{}\n\treturn func() {{\n\t\t{}\n\t}}\n}}\n\n{}\n",
        scan.setup.join("\n\t"),
        scan.call,
        scan.helpers.join("\n")
    );
    let test = |target: &str| {
        format!(
            r#"func TestTminusPlayback_{id}(t *testing.T) {{
	call := {target}TminusPlaybackSetup()
	returned := false
	{RECOVER}
	call()
	returned = true
}}
"#
        )
    };
    let package = &scan.package;
    let test_file = format!("z_tminus_playback_{id}_test.go");
    match import_path {
        None => vec![(
            test_file,
            format!(
                "package {package}\n\n{}{}\n{setup}",
                imports(&["runtime", "testing"]),
                test("")
            ),
        )],
        Some(path) => vec![
            (
                format!("z_tminus_playback_{id}_bridge_test.go"),
                format!("package {package}\n\n{}{setup}", imports(&[])),
            ),
            (
                test_file,
                format!(
                    "package {package}_test\n\nimport (\n\t\"runtime\"\n\t\"testing\"\n\n\ttminusTarget {path:?}\n)\n\n{}",
                    test("tminusTarget.")
                ),
            ),
        ],
    }
}

pub fn run_playback(
    pkg_dir: &Path,
    plan: Result<Replay, String>,
    timeout: Duration,
) -> PlaybackResult {
    match plan {
        Ok(replay) => replay.run(pkg_dir, timeout),
        Err(detail) => PlaybackResult {
            status: "skipped".into(),
            detail,
        },
    }
}

/// Runs `TestTminusPlayback_<id>` with overlay files keyed by name. `None` deletes a file.
fn run_test(
    pkg_dir: &Path,
    files: impl FnOnce(&str) -> Vec<(String, Option<String>)>,
    timeout: Duration,
) -> io::Result<std::process::Output> {
    // An overlay keeps concurrent go test commands from seeing each other's generated files.
    let temp = std::env::temp_dir().canonicalize()?;
    let mut index = 0;
    let (id, config, overlay) = loop {
        let id = format!("{}_{index}", std::process::id());
        let path = temp.join(format!("_tminus_playback_{id}.json"));
        match TempFileGuard::create(path) {
            Ok((file, guard)) => break (id, file, guard),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => index += 1,
            Err(e) => return Err(e),
        }
    };
    let mut replace = serde_json::Map::new();
    let mut guards = Vec::new();
    for (n, (name, source)) in files(&id).into_iter().enumerate() {
        let Some(source) = source else {
            replace.insert(name, "".into());
            continue;
        };
        let (mut file, guard) =
            TempFileGuard::create(temp.join(format!("_tminus_playback_{id}_{n}.src")))?;
        file.write_all(source.as_bytes())?;
        replace.insert(name, serde_json::to_value(&guard.0)?);
        guards.push(guard);
    }
    serde_json::to_writer(config, &serde_json::json!({ "Replace": replace }))?;
    crate::process::output(
        Command::new("go")
            .current_dir(pkg_dir)
            .args(["test", "-overlay"])
            .arg(&overlay.0)
            .args([
                "-count=1",
                "-run",
                &format!("^TestTminusPlayback_{id}$"),
                ".",
            ]),
        &[],
        timeout,
    )
}

fn test_source(pkg_name: &str, name: &str, call: &str) -> String {
    format!(
        r#"package {pkg_name}

import (
    "runtime"
    "testing"
)

func {name}(t *testing.T) {{
    defer func() {{
        if r := recover(); r != nil {{
            var pcs [8]uintptr
            frames := runtime.CallersFrames(pcs[:runtime.Callers(1, pcs[:])])
            for {{
                frame, more := frames.Next()
                if !more {{ break }}
                if frame.Function == "github.com/notJoon/tminus/tm.Assume" {{
                    caller, _ := frames.Next()
                    t.Logf("PLAYBACK_ASSUME: %s:%d", caller.File, caller.Line)
                    break
                }}
            }}
            t.Fatalf("PLAYBACK_PANIC: %v", r)
        }}
    }}()
    {call}
}}
"#
    )
}

fn build_go_args(
    program: &Program,
    func: &Func,
    model: &BTreeMap<String, String>,
) -> Result<Vec<String>, String> {
    let argument = |local: &LocalDecl| {
        let raw = model
            .get(&format!("input {}", local.name))
            .or_else(|| model.get(&local.name))
            .ok_or_else(|| format!("missing witness value for parameter {}", local.name))?;
        let ty = program
            .underlying(local.ty)
            .map_err(|_| format!("parameter {} type out of range", local.name))?;
        match ty {
            Type::Pointer { .. } if raw == "nil" => Ok(raw.clone()),
            Type::Int { .. } => normalize_int_literal(raw),
            Type::Bool if raw == "true" || raw == "false" => Ok(raw.clone()),
            Type::Bool => Err(format!("non-boolean witness {raw:?} for {}", local.name)),
            Type::String if raw.starts_with('"') && raw.ends_with('"') => Ok(raw.clone()),
            Type::String => Err(format!(
                "symbolic string witness {raw:?} for {}",
                local.name
            )),
            other => Err(format!(
                "unsupported playback parameter {} ({other:?})",
                local.name
            )),
        }
    };
    if func.params.is_empty() {
        // Go harness parameters are lowered to input choices in local declaration order.
        let count = func
            .body
            .iter()
            .filter(|stmt| matches!(stmt, Stmt::Choose { input: Some(_), .. }))
            .count();
        return func.locals.iter().take(count).map(argument).collect();
    }
    func.params
        .iter()
        .map(|id| {
            let local = func
                .locals
                .get(id.0 as usize)
                .ok_or("parameter local out of range")?;
            argument(local)
        })
        .collect()
}

fn normalize_int_literal(raw: &str) -> Result<String, String> {
    let s = raw.trim();
    if let Some(inner) = s.strip_prefix("(- ").and_then(|v| v.strip_suffix(')')) {
        let inner = inner.trim();
        if inner.bytes().all(|b| b.is_ascii_digit()) && !inner.is_empty() {
            return Ok(format!("-{inner}"));
        }
    }
    let digits = s.strip_prefix('-').unwrap_or(s);
    if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(s.to_owned());
    }
    Err(format!("non-integer witness {raw:?}"))
}

fn detect_package_name(pkg_dir: &Path) -> Option<String> {
    let entries = fs::read_dir(pkg_dir).ok()?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("go") {
            continue;
        }
        let content = fs::read_to_string(&path).ok()?;
        for line in content.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("package ") {
                let pkg = rest.split_whitespace().next()?;
                if !pkg.ends_with("_test") {
                    return Some(pkg.to_owned());
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assumption_site_distinguishes_a_helper_panic_from_a_harness_premise() {
        let replay = Replay {
            call: "Verify()".into(),
            panic_site: Some(("sample.go".into(), 7)),
            scan: None,
        };
        let log = |site: &str| {
            format!("PLAYBACK_ASSUME: {site}\nPLAYBACK_PANIC: tm.Assume: premise is false")
        };
        assert_eq!(
            replay.classify(false, &log("/tmp/sample.go:7")).status,
            "reproduced"
        );
        assert_eq!(
            replay.classify(false, &log("/tmp/sample.go:8")).status,
            "spurious"
        );
        assert_eq!(
            replay.classify(false, &log("/tmp/other.go:7")).status,
            "spurious"
        );
    }

    fn scan_replay() -> Replay {
        Replay {
            call: "nil_deref at p.go:3:1".into(),
            panic_site: None,
            scan: Some(ScanTest {
                package: "p".into(),
                imports: vec![("tminusImport0".into(), "example.org/q".into())],
                setup: vec!["var tminusArg0 *T".into()],
                call: "tminusArg0.M()".into(),
                helpers: vec!["func tminusAlloc() {}".into()],
            }),
        }
    }

    #[test]
    fn scan_preserves_model_literal() {
        use serde_json::json;
        let mut program = tminus_ir::parse_program(include_bytes!(
            "../../../testdata/quotient/quotient.program.golden.json"
        ))
        .unwrap()
        .into_inner();
        program.types = vec![Type::String];
        let replay = serde_json::from_value(json!({"package":"p","func":"F",
            "params":[{"name":"s","type":"string"}]}))
        .unwrap();
        let value = tminus_ir::ReplayValue::Bytes(b"@ID@".to_vec());
        let scan = crate::scan_playback::render(
            &program,
            &replay,
            &[("s", tminus_ir::ir::TypeId(0), &value)],
            &[],
        )
        .unwrap();
        for path in [None, Some("example.org/p")] {
            assert!(scan_sources(&scan, path, "7")[0].1.contains(r#""@ID@""#));
        }
    }

    #[test]
    fn scan_bridge_builds_arguments_outside_the_recovered_call() {
        let replay = scan_replay();
        let scan = replay.scan.as_ref().unwrap();
        let files = scan_sources(scan, Some("example.org/p"), "7_0");
        assert_eq!(
            files
                .iter()
                .map(|(name, _)| name.as_str())
                .collect::<Vec<_>>(),
            [
                "z_tminus_playback_7_0_bridge_test.go",
                "z_tminus_playback_7_0_test.go"
            ]
        );
        let (bridge, test) = (&files[0].1, &files[1].1);
        assert!(
            bridge.starts_with("package p\n\nimport (\n\ttminusImport0 \"example.org/q\"\n)\n")
        );
        assert!(bridge.contains("func TminusPlaybackSetup() func() {\n\tvar tminusArg0 *T\n\treturn func() {\n\t\ttminusArg0.M()\n\t}\n}"));
        assert!(bridge.contains("func tminusAlloc() {}"));
        assert!(!bridge.contains("testing"));
        assert!(test.starts_with("package p_test\n"));
        assert!(test.contains("tminusTarget \"example.org/p\""));
        let setup = test
            .find("call := tminusTarget.TminusPlaybackSetup()")
            .unwrap();
        assert!(setup < test.find("recover()").unwrap());
        assert!(test.contains("func TestTminusPlayback_7_0(t *testing.T)"));

        let files = scan_sources(scan, None, "7_0");
        assert_eq!(files.len(), 1);
        assert!(
            files[0].1.starts_with(
                "package p\n\nimport (\n\t\"runtime\"\n\t\"testing\"\n\ttminusImport0"
            )
        );
        assert!(files[0].1.contains("call := TminusPlaybackSetup()"));
    }

    #[test]
    fn scan_playback_reports_each_outcome() {
        let replay = scan_replay();
        let panic = replay.classify_scan(false, "PLAYBACK_PANIC: runtime error: boom");
        assert_eq!(
            (panic.status.as_str(), panic.detail.as_str()),
            ("reproduced", "nil_deref at p.go:3:1 -> runtime error: boom")
        );
        let idle = replay.classify_scan(true, "ok  \texample.org/p\t0.1s [no tests to run]");
        assert_eq!(
            (idle.status.as_str(), idle.detail.as_str()),
            ("error", "nil_deref at p.go:3:1: playback test did not run")
        );
        assert_eq!(
            replay
                .classify_scan(true, "ok  \texample.org/p\t0.1s")
                .status,
            "spurious"
        );
        assert!(
            replay
                .classify_scan(false, "FAIL\nPLAYBACK_EXIT: stopped")
                .detail
                .contains("stopped")
        );
        let build = replay.classify_scan(
            false,
            "# example.org/p\n./z_bridge_test.go:4:2: undefined: X\nFAIL\texample.org/p [build failed]",
        );
        assert_eq!(
            (build.status.as_str(), build.detail.as_str()),
            (
                "error",
                "nil_deref at p.go:3:1: build failed: ./z_bridge_test.go:4:2: undefined: X"
            )
        );
        let timeout = replay.run(Path::new("."), Duration::ZERO);
        assert_eq!(
            (timeout.status.as_str(), timeout.detail.as_str()),
            ("timeout", "playback timed out")
        );
    }

    #[test]
    fn non_panicking_traps_explain_skipped_playback() {
        for (kind, reason) in [
            (
                TrapKind::Unsupported,
                "unsupported construct; nothing to replay",
            ),
            (
                TrapKind::BitsCarry,
                "bits_carry violates a math/bits precondition; Go does not panic",
            ),
        ] {
            assert_eq!(
                Replay::skip_reason(ObligationKind::Trap(kind)),
                Some(reason)
            );
        }
    }
}
