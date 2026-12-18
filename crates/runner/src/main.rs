mod drift;
mod playback;
mod process;
mod verify;

use clap::Parser;
use runner::report::{IrDrift, ReportedObligation, SpecResult, indexed, md_cell};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};
use std::{env, fs, io};
use verify::{ProgramInput, QueryKind, VerificationMode, WorkerOptions, error_row, unrun_row};

#[derive(Parser)]
#[command(
    subcommand_negates_reqs = true,
    version,
    about = "Verify specs and report counterexamples"
)]
struct Cli {
    #[command(subcommand)]
    command: Option<CommandMode>,
    /// Print raw solver values in counterexamples
    #[arg(global = true, long)]
    raw_model: bool,
    /// Verify only the spec with this ID
    #[arg(global = true, long, value_name = "ID")]
    only: Option<String>,
    /// Wall-clock timeout per spec in seconds
    #[arg(global = true, long, value_name = "SECS", default_value_t = 60, value_parser = clap::value_parser!(u64).range(1..))]
    timeout: u64,
    /// Also write the Markdown report to this file
    #[arg(global = true, long, value_name = "FILE.md")]
    out: Option<PathBuf>,
    /// Compare per-spec IR hashes against a previous JSON report
    #[arg(global = true, long, value_name = "REPORT.json")]
    baseline: Option<PathBuf>,
    /// Write the JSON report to this file
    #[arg(global = true, long, value_name = "FILE")]
    json: Option<PathBuf>,
    /// Replay SAT Go-harness counterexamples natively via `go test`
    #[arg(global = true, long)]
    playback: bool,
    /// Spec files or directories of specs
    #[arg(required = true, value_name = "PATH")]
    paths: Vec<PathBuf>,
}

#[derive(clap::Subcommand)]
enum CommandMode {
    #[command(hide = true)]
    ReadIr {
        path: Option<PathBuf>,
        #[arg(long)]
        hash: bool,
    },
    #[command(hide = true)]
    Worker {
        index: usize,
        millis: u64,
        #[arg(long)]
        scan: bool,
    },
    /// Discover and verify Go harnesses and JSON specs
    Test {
        #[arg(default_value = "./...", value_name = "PATTERN")]
        patterns: Vec<PathBuf>,
    },
    /// Check runtime safety of exported Go functions and methods
    Scan { package: PathBuf },
}

fn is_spec(path: &Path) -> bool {
    path.as_os_str().as_encoded_bytes().ends_with(b".spec.json")
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LowerMode {
    Spec,
    Harness,
    Scan,
}

impl LowerMode {
    fn flag(self) -> &'static str {
        match self {
            LowerMode::Spec => "-spec",
            LowerMode::Harness => "-harness",
            LowerMode::Scan => "-scan",
        }
    }
}

/// Runs tminus-lower and returns its stdout, or its trimmed stderr on failure.
fn lower(path: &Path, flag: &str, only: Option<&str>, timeout: Duration) -> io::Result<Vec<u8>> {
    process::check(lower_output(path, flag, only, timeout)?)
}

fn exit(result: io::Result<()>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn lower_output(
    path: &Path,
    flag: &str,
    only: Option<&str>,
    timeout: Duration,
) -> io::Result<std::process::Output> {
    let start = Instant::now();
    let invoke = |mut cmd: Command, path: &Path| {
        if let Some(id) = only {
            cmd.args(["-spec-id", id]);
        }
        process::output(
            cmd.arg(flag).arg(path),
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

/// Owns the accumulated verification rows and enforces unique row/spec IDs
/// so every saved JSON report satisfies `runner::report::indexed` on reload.
#[derive(Default)]
struct Report {
    rows: Vec<SpecResult>,
    row_ids: HashSet<String>,
    spec_ids: HashSet<String>,
    missing_lower: bool,
}

impl Report {
    fn unique_row_id(&mut self, preferred: String) -> String {
        if self.row_ids.insert(preferred.clone()) {
            return preferred;
        }
        (2..)
            .map(|n| format!("{preferred}#{n}"))
            .find(|candidate| self.row_ids.insert(candidate.clone()))
            .expect("unbounded duplicate suffix sequence")
    }

    fn push_unrun(&mut self, id: String, stage: &str, err: &io::Error, elapsed: Option<Duration>) {
        let id = self.unique_row_id(id);
        let row = error_row(unrun_row(id), stage, err);
        self.rows.push(SpecResult {
            elapsed_ms: elapsed.map_or(0, |d| d.as_millis()),
            ..row
        });
    }

    fn input_error(&mut self, id: String, message: String) {
        self.push_unrun(id, "input", &io::Error::other(message), None);
    }

    fn lower_failure(&mut self, path: &Path, failure: io::Error) {
        self.missing_lower |= failure.kind() == io::ErrorKind::NotFound;
        let stage = if failure.kind() == io::ErrorKind::TimedOut {
            "lower"
        } else {
            "input"
        };
        self.push_unrun(path.display().to_string(), stage, &failure, None);
    }

    fn load_failure(&mut self, id: String, elapsed: Duration, err: &io::Error) {
        self.push_unrun(id, "input", err, Some(elapsed));
    }

    fn register_spec(&mut self, path: &Path, id: &str) -> bool {
        if self.spec_ids.insert(id.to_owned()) {
            return true;
        }
        self.input_error(
            id.to_owned(),
            format!("{}: duplicate spec id {id}", path.display()),
        );
        false
    }

    fn push_verified(&mut self, row: SpecResult, baseline: &BTreeMap<String, SpecResult>) {
        let ir_drift =
            row.ir_hash
                .as_ref()
                .zip(baseline.get(&row.id))
                .and_then(|(current, previous)| {
                    previous
                        .ir_hash
                        .as_ref()
                        .filter(|old| *old != current)
                        .map(|old| IrDrift {
                            previous_hash: old.clone(),
                            previous_verdict: previous.verdict.clone(),
                        })
                });
        let id = self.unique_row_id(row.id);
        self.rows.push(SpecResult {
            id,
            ir_drift,
            ..row
        });
    }

    fn has_matched_spec(&self) -> bool {
        !self.spec_ids.is_empty()
    }

    fn discover_inputs(
        &mut self,
        patterns: Vec<PathBuf>,
        timeout: Duration,
    ) -> Vec<(PathBuf, Duration)> {
        let mut inputs = Vec::new();
        let mut seen = HashSet::new();
        for pattern in patterns {
            let start = Instant::now();
            let paths = lower(&pattern, "-discover", None, timeout).and_then(|out| {
                serde_json::from_slice::<Vec<PathBuf>>(&out).map_err(io::Error::other)
            });
            match paths {
                Ok(paths) => {
                    let remaining = timeout.saturating_sub(start.elapsed());
                    for path in paths {
                        if seen.insert(path.clone()) {
                            inputs.push((path, remaining));
                        }
                    }
                }
                Err(e) => self.lower_failure(&pattern, e),
            }
        }
        inputs
    }

    fn collect_inputs(&mut self, paths: Vec<PathBuf>) -> Vec<PathBuf> {
        let mut inputs = Vec::new();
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
                        self.input_error(dir.display().to_string(), err.to_string());
                        continue;
                    }
                };
                for entry in entries {
                    match entry.and_then(|e| Ok((e.path(), e.file_type()?))) {
                        Ok((path, kind)) if kind.is_dir() => dirs.push(path),
                        Ok((path, _)) if is_spec(&path) => specs.push(path),
                        Ok(_) => {}
                        Err(err) => self.input_error(dir.display().to_string(), err.to_string()),
                    }
                }
            }
            specs.sort();
            inputs.extend(specs);
        }
        inputs
    }

    /// Lowers one input. Harness and scan modes emit one row per root, and a
    /// spec ID filter is applied by the lowerer in those modes.
    fn load_programs<'a>(
        &mut self,
        path: &'a Path,
        mode: LowerMode,
        only: Option<&str>,
        timeout: Duration,
    ) -> Vec<ProgramInput<'a>> {
        match self.try_load_programs(path, mode, only, timeout) {
            Ok(programs) => programs,
            Err(message) => {
                self.input_error(path.display().to_string(), message);
                vec![]
            }
        }
    }

    fn try_load_programs<'a>(
        &mut self,
        path: &'a Path,
        mode: LowerMode,
        only: Option<&str>,
        timeout: Duration,
    ) -> Result<Vec<ProgramInput<'a>>, String> {
        if mode == LowerMode::Spec && !is_spec(path) {
            if path.extension().is_none_or(|ext| ext != "json") {
                return Err("expected a .spec.json file, a directory, or a .json program".into());
            }
            return Ok(vec![ProgramInput::Direct(path)]);
        }
        let flag = mode.flag();
        let stdout = match lower(
            path,
            flag,
            only.filter(|_| mode != LowerMode::Spec),
            timeout,
        ) {
            Ok(bytes) => bytes,
            Err(failure) => {
                self.lower_failure(path, failure);
                return Ok(vec![]);
            }
        };
        if mode == LowerMode::Spec {
            return Ok(vec![ProgramInput::Lowered {
                id: path.display().to_string(),
                raw: stdout,
            }]);
        }
        #[derive(serde::Deserialize)]
        struct LowerRow {
            id: String,
            error: Option<String>,
            program: Option<Box<serde_json::value::RawValue>>,
        }
        if stdout.is_empty() && only.is_none() {
            return Err(format!("{flag} produced no results"));
        }
        let mut programs = Vec::new();
        for row in serde_json::Deserializer::from_slice(&stdout).into_iter::<LowerRow>() {
            let row = row.map_err(|e| e.to_string())?;
            if let Some(error) = row.error {
                if self.register_spec(path, &row.id) {
                    self.input_error(row.id, error);
                }
            } else if let Some(program) = row.program {
                programs.push(ProgramInput::Lowered {
                    id: row.id,
                    raw: program.get().as_bytes().to_vec(),
                });
            } else {
                return Err(format!("missing {flag} result for {}", row.id));
            }
        }
        Ok(programs)
    }

    fn to_markdown(&self, scan: bool) -> String {
        let mut md = String::from(if scan {
            "| spec | expect | verdict | result | obligations | ms |\n| --- | --- | --- | --- | ---: | ---: |\n"
        } else {
            "| spec | expect | verdict | result | ms |\n| --- | --- | --- | --- | ---: |\n"
        });
        let (mut pass, mut fail, mut timeout, mut error) = (0, 0, 0, 0);
        for row in &self.rows {
            let result = if passes(row) {
                pass += 1;
                "pass"
            } else {
                match row.verdict.as_str() {
                    "timeout" => timeout += 1,
                    "error" => error += 1,
                    _ => fail += 1,
                }
                "fail"
            };
            // Rows without an expectation never ran, so result and ms stay blank.
            let ran = !row.expect.is_empty();
            let mut cells = vec![
                md_cell(&row.id),
                row.expect.clone(),
                row.verdict.clone(),
                if ran { result } else { "fail" }.into(),
            ];
            if scan {
                let failed = matches!(row.verdict.as_str(), "error" | "timeout");
                cells.push(if row.obligations.is_empty() && failed {
                    "-".into()
                } else {
                    row.obligations.len().to_string()
                });
            }
            cells.push(if ran {
                row.elapsed_ms.to_string()
            } else {
                String::new()
            });
            md.push('|');
            for cell in cells {
                if cell.is_empty() {
                    md.push_str(" |");
                } else {
                    write!(md, " {cell} |").unwrap();
                }
            }
            md.push('\n');
        }
        for row in &self.rows {
            let mut details = Vec::new();
            if let Some(drift) = &row.ir_drift {
                details.push(if drift.previous_verdict == row.verdict {
                    "verdict unchanged, covered code changed".into()
                } else {
                    format!(
                        "covered code changed, verdict {} → {}",
                        md_cell(&drift.previous_verdict),
                        row.verdict
                    )
                });
            }
            if let Some(e) = &row.error {
                details.push(format!("{}: {}", e.stage, e.message));
            }
            if row.verdict == "vacuous" {
                details.push("premises unsatisfiable".into());
            }
            if row.conditional {
                details.push(format!("{} under assumptions", row.verdict));
            }
            for a in &row.assumptions {
                let mut site = format!("{} {} at {}", a.kind, a.target, a.location);
                if let Some(predicate) = &a.predicate {
                    write!(site, " {predicate}").unwrap();
                } else if let Some(limit) = a.implementor_limit {
                    write!(site, " (implementor limit {limit} exceeded)").unwrap();
                }
                details.push(site);
            }
            for ob in &row.obligations {
                let Some(model) = &ob.model else { continue };
                let location = match (&ob.path, ob.line, ob.col) {
                    (Some(path), Some(line), Some(col))
                        if ob.spec.is_none() || ob.kind != "postcondition" =>
                    {
                        format!("{path}:{line}:{col}")
                    }
                    _ => ob
                        .spec
                        .as_deref()
                        .unwrap_or("<unknown>")
                        .trim_start_matches(&format!("{}:", row.id))
                        .to_owned(),
                };
                let mut detail = match &ob.predicate {
                    Some(text) => format!(
                        "failed {}: {} ({location})",
                        ob.kind,
                        predicate_preview(text)
                    ),
                    None => format!("failed {} at {location}", ob.kind),
                };
                if !model.is_empty() {
                    let mut values: Vec<_> = model.iter().collect();
                    values.sort_by_key(|(name, _)| name.starts_with("post_"));
                    detail.push('\n');
                    for (name, value) in values {
                        write!(detail, "\n    {name} = {}", model_value(value)).unwrap();
                    }
                }
                details.push(detail);
            }
            if let Some(pb) = &row.playback {
                details.push(format!("playback ({}): {}", pb.status, pb.detail));
            }
            if !details.is_empty() {
                writeln!(md, "\n**{}**\n\n{}", row.id, details.join("\n\n")).unwrap();
            }
        }
        writeln!(
            md,
            "\n{pass} pass, {fail} fail, {timeout} timeout, {error} error"
        )
        .unwrap();
        md
    }
}

fn predicate_preview(text: &str) -> String {
    let mut lines = text.trim().lines();
    let mut chars = lines.next().unwrap_or_default().chars();
    let mut preview: String = chars.by_ref().take(64).collect();
    if chars.next().is_some() || lines.next().is_some() {
        preview.push('…');
    }
    preview
}

fn model_value(value: &str) -> String {
    if let Some(n) = value.strip_prefix("(- ").and_then(|s| s.strip_suffix(')'))
        && !n.is_empty()
        && n.bytes().all(|b| b.is_ascii_digit())
    {
        return format!("-{n}");
    }
    value.into()
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let baseline = if let Some(path) = &cli.baseline {
        match indexed(path, |row: &SpecResult| &row.id) {
            Ok(rows) => rows,
            Err(e) => {
                eprintln!("read baseline: {e}");
                return ExitCode::from(2);
            }
        }
    } else {
        BTreeMap::new()
    };
    let mut report = Report::default();
    let scan = matches!(cli.command, Some(CommandMode::Scan { .. }));
    let discover = matches!(cli.command, Some(CommandMode::Test { .. }));
    if cli.command.is_some() && !cli.paths.is_empty() {
        eprintln!("pass the package path after the subcommand");
        return ExitCode::from(2);
    }
    let timeout = Duration::from_secs(cli.timeout);
    let inputs = match cli.command {
        Some(CommandMode::ReadIr { path, hash }) => {
            return exit(verify::read_ir(path.as_deref(), hash));
        }
        Some(CommandMode::Worker {
            index,
            millis,
            scan,
        }) => {
            let opts = WorkerOptions {
                query: if scan {
                    QueryKind::Scan
                } else {
                    QueryKind::Check
                },
                plan_playback: cli.playback,
                raw_model: cli.raw_model,
            };
            return exit(verify::worker(index, opts, Duration::from_millis(millis)));
        }
        Some(CommandMode::Test { patterns }) => report.discover_inputs(patterns, timeout),
        Some(CommandMode::Scan { package }) => vec![(package, timeout)],
        None => {
            let discovery = Instant::now();
            let paths = report.collect_inputs(cli.paths);
            let remaining = timeout.saturating_sub(discovery.elapsed());
            paths.into_iter().map(|path| (path, remaining)).collect()
        }
    };
    if inputs.is_empty() && report.rows.is_empty() {
        eprintln!("no input specs found");
        return ExitCode::from(2);
    }
    let hash = cli.json.is_some() || cli.baseline.is_some();
    for (path, timeout) in inputs {
        let mode = if scan {
            LowerMode::Scan
        } else if discover && path.is_dir() {
            LowerMode::Harness
        } else {
            LowerMode::Spec
        };
        let started = Instant::now();
        let programs = report.load_programs(&path, mode, cli.only.as_deref(), timeout);
        let budget = timeout.saturating_sub(started.elapsed());
        for input in programs {
            let parsing = Instant::now();
            let (raw, specs) = match input.load(hash, budget) {
                Ok(program) => program,
                Err(e) => {
                    report.load_failure(input.id(), started.elapsed(), &e);
                    continue;
                }
            };
            drop(input);
            let verification = if scan {
                VerificationMode::Scan
            } else if cli.playback && mode == LowerMode::Harness {
                VerificationMode::Playback(&path)
            } else {
                VerificationMode::Check
            };
            let remaining = budget.saturating_sub(parsing.elapsed());
            for (index, spec) in specs.into_iter().enumerate() {
                if cli.only.as_ref().is_some_and(|id| *id != spec.id) {
                    continue;
                }
                if !report.register_spec(&path, &spec.id) {
                    continue;
                }
                let row = verification.verify(&raw, index, spec, remaining, cli.raw_model);
                report.push_verified(row, &baseline);
            }
        }
    }
    if let Some(id) = cli.only
        && !report.has_matched_spec()
        && !report
            .rows
            .iter()
            .any(|row| row.id == *id || row.verdict == "timeout")
    {
        report.input_error(id.clone(), format!("no spec matched {id}"));
    }
    if scan {
        fn priority(ob: &ReportedObligation) -> u8 {
            match &ob.model {
                None => 2,
                Some(model)
                    if model
                        .values()
                        .all(|v| matches!(v.as_str(), "0" | "nil" | "false" | "\"\"")) =>
                {
                    1
                }
                Some(_) => 0,
            }
        }
        for row in &mut report.rows {
            row.obligations.sort_by_key(priority);
        }
        report
            .rows
            .sort_by_key(|r| r.obligations.first().map_or(2, priority));
    }
    let markdown = report.to_markdown(scan);
    print!("{markdown}");
    let mut exit = if report.missing_lower {
        2
    } else {
        u8::from(!report.rows.iter().all(passes))
    };
    let outputs = [
        cli.out.map(|path| (path, markdown.into_bytes())),
        cli.json
            .map(|path| (path, serde_json::to_vec_pretty(&report.rows).unwrap())),
    ];
    for (path, bytes) in outputs.into_iter().flatten() {
        if let Err(err) = fs::write(&path, bytes) {
            eprintln!("write {}: {err}", path.display());
            exit = exit.max(1);
        }
    }
    ExitCode::from(exit)
}

/// `expect: "error"` means the spec could not be built, never that the solver or
/// witness extraction failed on a query that was built.
fn passes(row: &SpecResult) -> bool {
    row.expect == row.verdict
        && row
            .playback
            .as_ref()
            .is_none_or(|pb| matches!(pb.status.as_str(), "reproduced" | "skipped"))
        && (row.verdict != "error"
            || row
                .error
                .as_ref()
                .is_some_and(|e| matches!(e.stage.as_str(), "vc" | "encode")))
}

#[cfg(test)]
mod tests {
    use super::{model_value, predicate_preview};

    #[test]
    fn previews_long_and_multiline_predicates() {
        let prefix = "λ".repeat(64);
        assert_eq!(predicate_preview(&prefix), prefix);
        assert_eq!(
            predicate_preview(&format!("{prefix}x")),
            format!("{prefix}…")
        );
        assert_eq!(predicate_preview("(and a\n b)"), "(and a…");
    }

    #[test]
    fn formats_only_negative_integer_literals() {
        assert_eq!(model_value("(- 10)"), "-10");
        assert_eq!(model_value("(- (/ 1 2))"), "(- (/ 1 2))");
    }

    #[test]
    fn report_keeps_row_ids_unique_across_duplicate_specs_and_errors() {
        use super::{Path, Report, SpecResult, indexed};
        use std::collections::BTreeMap;

        let mut report = Report::default();
        let pkg = Path::new("pkg");
        assert!(report.register_spec(pkg, "VerifyDup"));
        report.push_verified(
            SpecResult {
                id: "VerifyDup".into(),
                expect: "unsat".into(),
                verdict: "unsat".into(),
                ..Default::default()
            },
            &BTreeMap::new(),
        );
        assert!(!report.register_spec(pkg, "VerifyDup"));
        report.input_error("bad.json".into(), "first failure".into());
        report.input_error("bad.json".into(), "second failure".into());

        let path =
            std::env::temp_dir().join(format!("tminus-unique-report-{}.json", std::process::id()));
        std::fs::write(&path, serde_json::to_vec(&report.rows).unwrap()).unwrap();
        let loaded = indexed(&path, |row: &SpecResult| &row.id);
        std::fs::remove_file(path).unwrap();
        let loaded = loaded.expect("all emitted report rows must have unique IDs");
        assert_eq!(loaded.len(), 4);
        assert!(loaded.contains_key("VerifyDup") && loaded.contains_key("VerifyDup#2"));
        assert!(loaded.contains_key("bad.json") && loaded.contains_key("bad.json#2"));
    }
}
