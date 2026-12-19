//! Discover inputs and interpret lowerer output before verification.
use crate::{process, verify::ProgramInput};
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};
use std::{env, fs, io};

pub enum InputError {
    Read(PathBuf, io::Error),
    Lower(PathBuf, io::Error),
    Root {
        path: PathBuf,
        id: String,
        message: String,
    },
}

/// A batch can contain usable inputs even when a sibling or the stream tail failed.
pub struct Inputs<T> {
    pub ready: Vec<T>,
    pub errors: Vec<InputError>,
}

impl<T> Inputs<T> {
    fn new() -> Self {
        Self {
            ready: Vec::new(),
            errors: Vec::new(),
        }
    }
}

fn is_spec(path: &Path) -> bool {
    path.as_os_str().as_encoded_bytes().ends_with(b".spec.json")
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LowerMode {
    Spec,
    Harness,
    Scan,
}

/// Runs tminus-lower and returns its stdout, or its trimmed stderr on failure.
fn lower(
    path: &Path,
    flags: &[&str],
    only: Option<&str>,
    timeout: Duration,
) -> io::Result<Vec<u8>> {
    process::check(lower_output(path, flags, only, timeout)?)
}

fn lower_output(
    path: &Path,
    flags: &[&str],
    only: Option<&str>,
    timeout: Duration,
) -> io::Result<std::process::Output> {
    let start = Instant::now();
    let invoke = |mut cmd: Command, path: &Path| {
        if let Some(id) = only {
            cmd.args(["-spec-id", id]);
        }
        process::output(
            cmd.args(flags).arg(path),
            &[],
            timeout.saturating_sub(start.elapsed()),
        )
    };
    if let Some(bin) = env::var_os("TMINUS_LOWER") {
        return invoke(Command::new(&bin), path).map_err(|err| {
            io::Error::new(
                err.kind(),
                format!("TMINUS_LOWER={} ({err})", Path::new(&bin).display()),
            )
        });
    }
    let name = format!("tminus-lower{}", env::consts::EXE_SUFFIX);
    let sibling = env::current_exe()?.with_file_name(&name);
    for bin in [&sibling, Path::new(&name)] {
        match invoke(Command::new(bin), path) {
            Err(err) if err.kind() == io::ErrorKind::NotFound => continue,
            other => return other,
        }
    }
    let cwd = env::current_dir()?;
    if let Some(root) = cwd.ancestors().find(|dir| {
        dir.join("cmd/tminus-lower/main.go").is_file()
            && fs::read_to_string(dir.join("go.mod")).is_ok_and(|s| {
                s.lines()
                    .any(|line| line.trim() == "module github.com/notJoon/tminus")
            })
    }) {
        let mut cmd = Command::new("go");
        cmd.current_dir(root).args(["run", "./cmd/tminus-lower"]);
        return invoke(cmd, &cwd.join(path)).map_err(|err| {
            io::Error::new(
                err.kind(),
                format!(
                    "tried {}, PATH, then go run ./cmd/tminus-lower: {err}",
                    sibling.display()
                ),
            )
        });
    }
    Err(io::Error::new(
        io::ErrorKind::NotFound,
        format!(
            "tried {}, tminus-lower on PATH, then go run ./cmd/tminus-lower (outside checkout). Run mise run install in the checkout.",
            sibling.display()
        ),
    ))
}

pub fn discover(patterns: Vec<PathBuf>, timeout: Duration) -> Inputs<(PathBuf, Duration)> {
    let mut inputs = Inputs::new();
    let mut seen = HashSet::new();
    for pattern in patterns {
        let start = Instant::now();
        let paths = lower(&pattern, &["-discover"], None, timeout)
            .and_then(|out| serde_json::from_slice::<Vec<PathBuf>>(&out).map_err(io::Error::other));
        match paths {
            Ok(paths) => {
                let remaining = timeout.saturating_sub(start.elapsed());
                inputs.ready.extend(
                    paths
                        .into_iter()
                        .filter(|path| seen.insert(path.clone()))
                        .map(|path| (path, remaining)),
                );
            }
            Err(error) => inputs.errors.push(InputError::Lower(pattern, error)),
        }
    }
    inputs
}

pub fn collect(paths: Vec<PathBuf>, timeout: Duration) -> Inputs<(PathBuf, Duration)> {
    let start = Instant::now();
    let mut inputs = Vec::new();
    let mut errors = Vec::new();
    for path in paths {
        if !path.is_dir() {
            inputs.push(path);
            continue;
        }
        let mut dirs = vec![path];
        let mut specs = Vec::new();
        while let Some(dir) = dirs.pop() {
            let entries = match fs::read_dir(&dir) {
                Ok(entries) => entries,
                Err(err) => {
                    errors.push(InputError::Read(dir, err));
                    continue;
                }
            };
            for entry in entries {
                match entry.and_then(|e| Ok((e.path(), e.file_type()?))) {
                    Ok((path, kind)) if kind.is_dir() => dirs.push(path),
                    Ok((path, _)) if is_spec(&path) => specs.push(path),
                    Ok(_) => {}
                    Err(err) => errors.push(InputError::Read(dir.clone(), err)),
                }
            }
        }
        specs.sort();
        inputs.extend(specs);
    }
    let remaining = timeout.saturating_sub(start.elapsed());
    Inputs {
        ready: inputs.into_iter().map(|path| (path, remaining)).collect(),
        errors,
    }
}

impl LowerMode {
    fn flag(self) -> &'static str {
        match self {
            LowerMode::Spec => "-spec",
            LowerMode::Harness => "-harness",
            LowerMode::Scan => "-scan",
        }
    }

    pub fn list(self, path: &Path, timeout: Duration) -> io::Result<Vec<String>> {
        let raw = lower(path, &["-list", self.flag()], None, timeout)?;
        Ok(serde_json::from_slice(&raw)?)
    }

    pub fn load<'a>(
        self,
        path: &'a Path,
        only: Option<&str>,
        timeout: Duration,
    ) -> Inputs<ProgramInput<'a>> {
        let mut inputs = Inputs::new();
        if self == Self::Spec && !is_spec(path) {
            if path.extension().is_some_and(|ext| ext == "json") {
                inputs.ready.push(ProgramInput::Direct(path));
            } else {
                inputs.errors.push(InputError::Read(
                    path.into(),
                    io::Error::other("expected a .spec.json file, a directory, or a .json program"),
                ));
            }
            return inputs;
        }
        match lower(
            path,
            &[self.flag()],
            only.filter(|_| self != Self::Spec),
            timeout,
        ) {
            Ok(raw) if self == Self::Spec => inputs.ready.push(ProgramInput::Lowered {
                id: path.display().to_string(),
                raw,
            }),
            Ok(raw) => return parse_roots(path, self.flag(), &raw, only),
            Err(err) => inputs.errors.push(InputError::Lower(path.into(), err)),
        }
        inputs
    }
}

fn parse_roots<'a>(
    path: &'a Path,
    flag: &str,
    stdout: &[u8],
    only: Option<&str>,
) -> Inputs<ProgramInput<'a>> {
    #[derive(serde::Deserialize)]
    struct LowerRow {
        id: String,
        error: Option<String>,
        program: Option<Box<serde_json::value::RawValue>>,
    }

    let mut inputs = Inputs::new();
    for row in serde_json::Deserializer::from_slice(stdout).into_iter::<LowerRow>() {
        match row {
            Ok(LowerRow {
                id,
                error: Some(message),
                ..
            }) => inputs.errors.push(InputError::Root {
                path: path.into(),
                id,
                message,
            }),
            Ok(LowerRow {
                id,
                program: Some(program),
                ..
            }) => inputs.ready.push(ProgramInput::Lowered {
                id,
                raw: Box::<str>::from(program).into_string().into_bytes(),
            }),
            Ok(row) => inputs.errors.push(InputError::Read(
                path.into(),
                io::Error::other(format!("missing {flag} result for {}", row.id)),
            )),
            Err(error) => {
                inputs
                    .errors
                    .push(InputError::Read(path.into(), error.into()));
                break;
            }
        }
    }
    if inputs.ready.is_empty() && inputs.errors.is_empty() && only.is_none() {
        inputs.errors.push(InputError::Read(
            path.into(),
            io::Error::other(format!("{flag} produced no results")),
        ));
    }
    inputs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_stream_preserves_complete_roots_and_the_failing_path() {
        let path = Path::new("pkg");
        let batch = parse_roots(
            path,
            "-scan",
            br#"{"id":"A","program":{"version":5}}
            {"id":"B","error":"unsupported"} {"id":"#,
            None,
        );
        assert!(
            matches!(batch.ready.as_slice(), [ProgramInput::Lowered { id, raw }]
            if id == "A" && raw == br#"{"version":5}"#)
        );
        assert!(matches!(batch.errors.as_slice(),
            [InputError::Root { id, message, .. }, InputError::Read(failed, _)]
            if id == "B" && message == "unsupported" && failed == path));
    }

    #[test]
    fn empty_root_stream_is_valid_with_a_filter() {
        let path = Path::new("pkg");
        assert!(parse_roots(path, "-scan", b"", Some("X")).errors.is_empty());
        assert!(
            matches!(parse_roots(path, "-scan", b"", None).errors.as_slice(),
            [InputError::Read(_, err)] if err.to_string() == "-scan produced no results")
        );
    }
}
