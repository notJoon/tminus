use runner::report::{PlaybackResult, SpecResult};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use vcgen::ir::{Program, Spec, Type};

struct TempFileGuard(PathBuf);

impl TempFileGuard {
    fn create(path: PathBuf) -> io::Result<(fs::File, Self)> {
        let file = fs::File::create_new(&path)?;
        Ok((file, Self(path)))
    }
}

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Replays the first SAT witness of a Go harness natively via `go test` to
/// distinguish real Go reproductions from model-only counterexamples.
pub fn run_playback(
    pkg_dir: &Path,
    program: &Program,
    spec: &Spec,
    row: &SpecResult,
) -> PlaybackResult {
    if row.conditional {
        return PlaybackResult {
            status: "skipped".into(),
            detail: "harness depends on abstract/external assumptions".into(),
        };
    }
    let Some((ob, model)) = row
        .obligations
        .iter()
        .find_map(|ob| Some((ob, ob.model.as_ref()?)))
    else {
        return PlaybackResult {
            status: "skipped".into(),
            detail: "no counterexample model available".into(),
        };
    };
    if ob.kind == "loop_exhaustion" {
        return PlaybackResult {
            status: "skipped".into(),
            detail: "verification loop bound exceeded".into(),
        };
    }
    let Some(func) = program.funcs.get(spec.harness.0 as usize) else {
        return PlaybackResult {
            status: "skipped".into(),
            detail: "missing harness function in IR".into(),
        };
    };
    let args = match build_go_args(program, func, model) {
        Ok(args) => args,
        Err(reason) => {
            return PlaybackResult {
                status: "skipped".into(),
                detail: reason,
            };
        }
    };
    let pkg_name = match detect_package_name(pkg_dir) {
        Some(name) => name,
        None => {
            return PlaybackResult {
                status: "error".into(),
                detail: format!(
                    "could not determine Go package name in {}",
                    pkg_dir.display()
                ),
            };
        }
    };

    let call_expr = format!("{}({})", spec.id, args.join(", "));
    let output = match run_test(pkg_dir, &pkg_name, &call_expr) {
        Ok(out) => out,
        Err(err) => {
            return PlaybackResult {
                status: "error".into(),
                detail: format!("run playback test: {err}"),
            };
        }
    };

    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if let Some(line) = combined.lines().find(|l| l.contains("PLAYBACK_PANIC:")) {
        let msg = line
            .split_once("PLAYBACK_PANIC:")
            .map_or(line.trim(), |(_, rhs)| rhs.trim());
        if let Some(site) = combined
            .lines()
            .find_map(|l| l.split_once("PLAYBACK_ASSUME: "))
            && let Some((file, line)) = site.1.rsplit_once(':')
            && !(ob.kind == "no_panic"
                && ob.line == line.parse().ok()
                && ob
                    .path
                    .as_ref()
                    .is_some_and(|path| Path::new(file).ends_with(path)))
        {
            return PlaybackResult {
                status: "spurious".into(),
                detail: format!("{call_expr} violated tm.Assume ({msg})"),
            };
        }
        return PlaybackResult {
            status: "reproduced".into(),
            detail: format!("{call_expr} -> {msg}"),
        };
    }
    if output.status.success() {
        return PlaybackResult {
            status: "spurious".into(),
            detail: format!("{call_expr} passed natively without panicking"),
        };
    }
    let first_err = combined
        .lines()
        .find(|l| !l.trim().is_empty())
        .unwrap_or("go test failed")
        .trim();
    PlaybackResult {
        status: "error".into(),
        detail: format!("{call_expr}: {first_err}"),
    }
}

fn run_test(pkg_dir: &Path, pkg_name: &str, call: &str) -> io::Result<std::process::Output> {
    // An overlay keeps concurrent go test commands from seeing each other's generated files.
    let pkg_dir = pkg_dir.canonicalize()?;
    let mut index = 0;
    let (id, mut file, source) = loop {
        let id = format!("{}_{index}", std::process::id());
        let path = pkg_dir.join(format!("_tminus_playback_{id}.src"));
        match TempFileGuard::create(path) {
            Ok((file, source)) => break (id, file, source),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => index += 1,
            Err(e) => return Err(e),
        }
    };
    let name = format!("TestTminusPlayback_{id}");
    write!(
        file,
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
    )?;
    drop(file);
    let (config, overlay) =
        TempFileGuard::create(pkg_dir.join(format!("_tminus_playback_{id}.json")))?;
    let test = format!("z_tminus_playback_{id}_test.go");
    serde_json::to_writer(config, &serde_json::json!({"Replace": {test: source.0}}))?;
    Command::new("go")
        .current_dir(pkg_dir)
        .args(["test", "-overlay"])
        .arg(&overlay.0)
        .args(["-count=1", "-run", &format!("^{name}$"), "."])
        .output()
}

fn build_go_args(
    program: &Program,
    func: &vcgen::ir::Func,
    model: &BTreeMap<String, String>,
) -> Result<Vec<String>, String> {
    let param_locals: Vec<vcgen::ir::LocalId> = if !func.params.is_empty() {
        func.params.clone()
    } else {
        func.locals
            .iter()
            .enumerate()
            .filter_map(|(idx, local)| {
                if !local.name.is_empty() && model.contains_key(&format!("input {}", local.name)) {
                    Some(vcgen::ir::LocalId(idx as u32))
                } else {
                    None
                }
            })
            .collect()
    };
    let mut args = Vec::with_capacity(param_locals.len());
    for param_id in param_locals {
        let local = func
            .locals
            .get(param_id.0 as usize)
            .ok_or_else(|| "parameter local out of range".to_owned())?;
        let raw = model
            .get(&format!("input {}", local.name))
            .or_else(|| model.get(&local.name))
            .ok_or_else(|| format!("missing witness value for parameter {}", local.name))?;
        let base = resolve_underlying(program, local.ty)
            .ok_or_else(|| format!("parameter {} type out of range", local.name))?;
        match base {
            Type::Int { .. } => {
                let cleaned = normalize_int_literal(raw)?;
                args.push(cleaned);
            }
            Type::Bool => {
                if raw == "true" || raw == "false" {
                    args.push(raw.clone());
                } else {
                    return Err(format!("non-boolean witness {raw:?} for {}", local.name));
                }
            }
            Type::String => {
                if raw.starts_with('"') && raw.ends_with('"') {
                    args.push(raw.clone());
                } else {
                    return Err(format!(
                        "symbolic string witness {raw:?} for {}",
                        local.name
                    ));
                }
            }
            other => {
                return Err(format!(
                    "unsupported playback parameter {} ({other:?})",
                    local.name
                ));
            }
        }
    }
    Ok(args)
}

fn resolve_underlying(program: &Program, mut id: vcgen::ir::TypeId) -> Option<&Type> {
    for _ in 0..32 {
        match program.types.get(id.0 as usize)? {
            Type::Named { underlying, .. } => id = *underlying,
            other => return Some(other),
        }
    }
    None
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
