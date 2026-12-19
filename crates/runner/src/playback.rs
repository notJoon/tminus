use runner::report::PlaybackResult;
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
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
    call: String,
    panic_site: Option<(PathBuf, u32)>,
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
        let panic_site = match (ob.kind, ob.origin.span) {
            (ObligationKind::Trap(TrapKind::Panic), Some(span)) => program
                .files
                .get(span.file.0 as usize)
                .map(|file| (PathBuf::from(&file.path), span.line)),
            _ => None,
        };
        Ok(Self {
            call: format!("{}({})", spec.id, args.join(", ")),
            panic_site,
        })
    }

    fn run(&self, pkg_dir: &Path, timeout: Duration) -> PlaybackResult {
        let Some(pkg_name) = detect_package_name(pkg_dir) else {
            return PlaybackResult {
                status: "error".into(),
                detail: format!(
                    "could not determine Go package name in {}",
                    pkg_dir.display()
                ),
            };
        };
        match run_test(pkg_dir, &pkg_name, &self.call, timeout) {
            Ok(output) => {
                let combined = format!(
                    "{}\n{}",
                    String::from_utf8_lossy(&output.stdout),
                    String::from_utf8_lossy(&output.stderr)
                );
                self.classify(output.status.success(), &combined)
            }
            Err(err) if err.kind() == io::ErrorKind::TimedOut => PlaybackResult {
                status: "timeout".into(),
                detail: "playback timed out".into(),
            },
            Err(err) => PlaybackResult {
                status: "error".into(),
                detail: format!("run playback test: {err}"),
            },
        }
    }

    fn classify(&self, success: bool, output: &str) -> PlaybackResult {
        let call = &self.call;
        let marker = |prefix: &str| {
            output
                .lines()
                .find_map(|line| line.split_once(prefix).map(|(_, msg)| msg.trim()))
        };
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

fn run_test(
    pkg_dir: &Path,
    pkg_name: &str,
    call: &str,
    timeout: Duration,
) -> io::Result<std::process::Output> {
    // An overlay keeps concurrent go test commands from seeing each other's generated files.
    let temp = std::env::temp_dir().canonicalize()?;
    let mut index = 0;
    let (id, mut file, source) = loop {
        let id = format!("{}_{index}", std::process::id());
        let path = temp.join(format!("_tminus_playback_{id}.src"));
        match TempFileGuard::create(path) {
            Ok((file, source)) => break (id, file, source),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => index += 1,
            Err(e) => return Err(e),
        }
    };
    let name = format!("TestTminusPlayback_{id}");
    file.write_all(test_source(pkg_name, &name, call).as_bytes())?;
    drop(file);
    let (config, overlay) =
        TempFileGuard::create(temp.join(format!("_tminus_playback_{id}.json")))?;
    let test = format!("z_tminus_playback_{id}_test.go");
    serde_json::to_writer(config, &serde_json::json!({"Replace": {test: source.0}}))?;
    crate::process::output(
        Command::new("go")
            .current_dir(pkg_dir)
            .args(["test", "-overlay"])
            .arg(&overlay.0)
            .args(["-count=1", "-run", &format!("^{name}$"), "."]),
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
