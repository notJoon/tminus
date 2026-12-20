mod drift;
mod input;
mod output;
mod playback;
mod process;
mod scan_playback;
mod verify;

use clap::Parser;
use input::{InputError, Inputs, LowerMode};
use output::Report;
use runner::report::{SpecResult, indexed};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};
use std::{fs, io};
use verify::{QueryKind, VerificationMode, WorkerOptions};

#[derive(Parser)]
#[command(
    name = "tminus",
    subcommand_negates_reqs = true,
    version = concat!(env!("CARGO_PKG_VERSION"), " (", env!("TMINUS_REVISION"), ")"),
    about = "Verify specs and report counterexamples"
)]
struct Cli {
    #[command(subcommand)]
    command: Option<CommandMode>,
    /// Print raw solver values in counterexamples
    #[arg(global = true, long)]
    raw_model: bool,
    /// Verify only the spec with this ID (scan: Function or Type.Method)
    #[arg(global = true, long, value_name = "ID", value_parser = clap::builder::NonEmptyStringValueParser::new())]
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
    /// Replay SAT counterexamples of Go harnesses and scans natively via `go test`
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
        #[arg(long)]
        plan_playback: bool,
    },
    /// Discover and verify Go harnesses and JSON specs
    Test {
        #[arg(default_value = "./...", value_name = "PATTERN")]
        patterns: Vec<PathBuf>,
    },
    /// Check runtime safety of exported Go functions and methods
    Scan {
        /// Go package directory to scan
        package: PathBuf,
    },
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

#[derive(Default)]
struct Run {
    report: Report,
    spec_ids: HashSet<String>,
    incomplete_search: bool,
    missing_lower: bool,
}

impl Run {
    fn load_failure(&mut self, id: String, elapsed: Duration, err: &io::Error) {
        self.incomplete_search = true;
        self.report.push_unrun(id, "input", err, Some(elapsed));
    }

    fn register_spec(&mut self, path: &Path, id: &str) -> bool {
        if self.spec_ids.insert(id.to_owned()) {
            return true;
        }
        self.report.input_error(
            id.to_owned(),
            format!("{}: duplicate spec id {id}", path.display()),
        );
        false
    }

    fn record_inputs<T>(&mut self, batch: Inputs<T>) -> Vec<T> {
        for error in batch.errors {
            match error {
                InputError::Read(path, err) => {
                    self.incomplete_search = true;
                    self.report
                        .push_unrun(path.display().to_string(), "input", &err, None);
                }
                InputError::Lower(path, err) => {
                    self.incomplete_search = true;
                    self.missing_lower |= err.kind() == io::ErrorKind::NotFound;
                    self.report
                        .push_unrun(path.display().to_string(), "lower", &err, None);
                }
                InputError::Root { path, id, message } => {
                    if self.register_spec(&path, &id) {
                        self.report
                            .push_unrun(id, "lower", &io::Error::other(message), None);
                    }
                }
            }
        }
        batch.ready
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let discover = matches!(cli.command, Some(CommandMode::Test { .. }));
    if cli.playback && !discover && !matches!(cli.command, Some(CommandMode::Scan { .. })) {
        eprintln!(
            "--playback replays counterexamples natively and is only supported by tminus test and tminus scan"
        );
        return ExitCode::from(2);
    }
    let baseline = if let Some(path) = &cli.baseline {
        match indexed(path, |row: &SpecResult| &row.id) {
            Ok(rows) => rows,
            Err(e) => {
                eprintln!("read baseline {e}");
                return ExitCode::from(2);
            }
        }
    } else {
        BTreeMap::new()
    };
    let scan = matches!(cli.command, Some(CommandMode::Scan { .. }));
    if cli.command.is_some() && !cli.paths.is_empty() {
        eprintln!("pass the package path after the subcommand");
        return ExitCode::from(2);
    }
    let timeout = Duration::from_secs(cli.timeout);
    let paths = match &cli.command {
        Some(CommandMode::Test { patterns }) => patterns.as_slice(),
        Some(CommandMode::Scan { package }) => std::slice::from_ref(package),
        _ => &cli.paths,
    };
    let locations = paths
        .iter()
        .map(|p| p.display().to_string())
        .collect::<Vec<_>>()
        .join(" ");
    let inputs = match cli.command {
        Some(CommandMode::ReadIr { path, hash }) => {
            return exit(verify::read_ir(path.as_deref(), hash));
        }
        Some(CommandMode::Worker {
            index,
            millis,
            scan,
            plan_playback,
        }) => {
            let opts = WorkerOptions {
                query: if scan {
                    QueryKind::Scan
                } else {
                    QueryKind::Check
                },
                plan_playback,
                raw_model: cli.raw_model,
            };
            return exit(verify::worker(index, opts, Duration::from_millis(millis)));
        }
        Some(CommandMode::Test { patterns }) => input::discover(patterns, timeout),
        Some(CommandMode::Scan { package }) => {
            if package.ends_with("...") {
                eprintln!(
                    "scan takes one package directory, not a pattern: {locations} (use tminus test for patterns)"
                );
                return ExitCode::from(2);
            }
            if !package.is_dir() {
                eprintln!("scan takes one package directory: {locations}");
                return ExitCode::from(2);
            }
            Inputs {
                ready: vec![(package, timeout)],
                errors: vec![],
            }
        }
        None => input::collect(cli.paths, timeout),
    };
    let mut run = Run::default();
    let inputs = run.record_inputs(inputs);
    if inputs.is_empty() && !run.incomplete_search {
        let detail = if discover {
            "looked for *.spec.json files and VerifyXxx functions in *_tminus_test.go files"
        } else {
            "looked for *.spec.json files; use tminus test to also run Go harnesses"
        };
        eprintln!("no input specs found in {locations} ({detail})");
        return ExitCode::from(2);
    }
    let mut list_dirs = Vec::new();
    let mut scan_names = Vec::new();
    let mut scan_summary = None;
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
        let programs = run.record_inputs(mode.load(&path, cli.only.as_deref(), timeout));
        let budget = timeout.saturating_sub(started.elapsed());
        if cli.only.is_some() && mode == LowerMode::Harness && programs.is_empty() {
            list_dirs.push((mode, path.clone(), budget));
        }
        for input in programs {
            let parsing = Instant::now();
            let (raw, specs) = match input.load(hash, budget) {
                Ok(program) => program,
                Err(e) => {
                    run.load_failure(input.id(), started.elapsed(), &e);
                    continue;
                }
            };
            drop(input);
            let verification = if scan {
                VerificationMode::Scan(cli.playback.then_some(path.as_path()))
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
                if !run.register_spec(&path, &spec.id) {
                    continue;
                }
                let row = verification.verify(&raw, index, spec, remaining, cli.raw_model);
                run.report.push_verified(row, &baseline);
            }
        }
        if scan {
            let names = LowerMode::Scan.list(&path, timeout).ok();
            let total = names.as_ref().map(Vec::len);
            scan_names = names.unwrap_or_default();
            scan_summary = Some(output::ScanSummary {
                playback: cli.playback,
                total,
                selected: cli
                    .only
                    .as_ref()
                    .map(|id| usize::from(scan_names.contains(id))),
            });
        }
    }
    let unmatched = cli
        .only
        .filter(|id| !run.incomplete_search && !run.spec_ids.contains(id));
    if let Some(id) = &unmatched {
        let suffix = format!(".{id}");
        let folded = id.to_lowercase();
        // Go's frontend.FuncName qualifies method IDs as Type.Method.
        let mut suggestions: Vec<_> = list_dirs
            .into_iter()
            .filter_map(|(mode, path, timeout)| mode.list(&path, timeout).ok())
            .flatten()
            .chain(scan_names)
            .filter(|name| name.ends_with(&suffix) || name.to_lowercase() == folded)
            .collect();
        suggestions.sort();
        suggestions.dedup();
        suggestions.truncate(5);
        let hint = if suggestions.is_empty() {
            String::new()
        } else {
            format!(" (did you mean {}?)", suggestions.join(", "))
        };
        eprintln!("no spec matched {id} in {locations}{hint}");
    }
    let mut report = run.report;
    if scan {
        report.sort_for_scan();
    }
    let markdown = report.to_markdown(scan_summary, cli.timeout);
    print!("{markdown}");
    let mut exit = if run.missing_lower || unmatched.is_some() {
        2
    } else {
        u8::from(!report.all_passed())
    };
    let outputs = [
        cli.out.map(|path| (path, markdown.into_bytes())),
        cli.json.map(|path| (path, report.to_json())),
    ];
    for (path, bytes) in outputs.into_iter().flatten() {
        if let Err(err) = fs::write(&path, bytes) {
            eprintln!("write {}: {err}", path.display());
            exit = 2;
        }
    }
    ExitCode::from(exit)
}

#[cfg(test)]
mod tests {
    #[test]
    fn report_keeps_row_ids_unique_across_duplicate_specs_and_errors() {
        use super::{Path, Run, SpecResult, indexed};
        use std::collections::BTreeMap;

        let mut run = Run::default();
        let pkg = Path::new("pkg");
        assert!(run.register_spec(pkg, "VerifyDup"));
        run.report.push_verified(
            SpecResult {
                id: "VerifyDup".into(),
                expect: "unsat".into(),
                verdict: "unsat".into(),
                ..Default::default()
            },
            &BTreeMap::new(),
        );
        assert!(!run.register_spec(pkg, "VerifyDup"));
        run.report
            .input_error("bad.json".into(), "first failure".into());
        run.report
            .input_error("bad.json".into(), "second failure".into());

        let path =
            std::env::temp_dir().join(format!("tminus-unique-report-{}.json", std::process::id()));
        std::fs::write(&path, run.report.to_json()).unwrap();
        let loaded = indexed(&path, |row: &SpecResult| &row.id);
        std::fs::remove_file(path).unwrap();
        let loaded = loaded.expect("all emitted report rows must have unique IDs");
        assert_eq!(loaded.len(), 4);
        assert!(loaded.contains_key("VerifyDup") && loaded.contains_key("VerifyDup#2"));
        assert!(loaded.contains_key("bad.json") && loaded.contains_key("bad.json#2"));
    }
}
