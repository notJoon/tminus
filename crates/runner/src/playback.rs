use runner::report::{PlaybackResult, SpecResult};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use vcgen::ir::{Program, Spec, Type};

struct TempFileGuard(PathBuf);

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
    let Some(model) = row.obligations.iter().find_map(|ob| ob.model.as_ref()) else {
        return PlaybackResult {
            status: "skipped".into(),
            detail: "no counterexample model available".into(),
        };
    };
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

    let tmp_path = pkg_dir.join("z_tminus_playback_tmp_test.go");
    let _guard = TempFileGuard(tmp_path.clone());
    let call_expr = format!("{}({})", spec.id, args.join(", "));
    let src = format!(
        "package {pkg_name}\n\nimport \"testing\"\n\nfunc TestTminusPlayback(t *testing.T) {{\n\tdefer func() {{\n\t\tif r := recover(); r != nil {{\n\t\t\tt.Fatalf(\"PLAYBACK_PANIC: %v\", r)\n\t\t}}\n\t}}()\n\t{call_expr}\n}}\n"
    );
    if let Err(err) = fs::write(&tmp_path, src) {
        return PlaybackResult {
            status: "error".into(),
            detail: format!("write playback test: {err}"),
        };
    }

    let output = match Command::new("go")
        .current_dir(pkg_dir)
        .args(["test", "-count=1", "-run", "^TestTminusPlayback$", "."])
        .output()
    {
        Ok(out) => out,
        Err(err) => {
            return PlaybackResult {
                status: "error".into(),
                detail: format!("invoke go test: {err}"),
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
        if msg.contains("tm.Assume: premise is false") {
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
            .get(&local.name)
            .or_else(|| model.get(&format!("input {}", local.name)))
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
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with("z_tminus_playback") {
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
