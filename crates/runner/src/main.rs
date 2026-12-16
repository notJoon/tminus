mod drift;
mod playback;

use clap::Parser;
use runner::report::{
    BuildError, IrDrift, ReportedAssumption, ReportedObligation, SpecResult, indexed, md_cell,
};
use runner::{Verdict, run_with_model};
use smtenc::{EncoderConfig, encode};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};
use std::{env, fs, io};
use vcgen::ir::{Expect, Program};
use vcgen::{ObligationId, ObligationKind, generate};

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
    /// Z3 timeout per spec in seconds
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
    /// Discover and verify Go harnesses and JSON specs
    Test {
        #[arg(default_value = "./...")]
        pattern: PathBuf,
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

struct LowerFailure {
    not_found: bool,
    message: String,
}

/// Runs tminus-lower and returns its stdout, or its trimmed stderr on failure.
fn lower(path: &Path, flag: &str, only: Option<&str>) -> Result<Vec<u8>, LowerFailure> {
    let output = lower_output(path, flag, only).map_err(|e| LowerFailure {
        not_found: e.kind() == io::ErrorKind::NotFound,
        message: e.to_string(),
    })?;
    if !output.status.success() {
        return Err(LowerFailure {
            not_found: false,
            message: String::from_utf8_lossy(&output.stderr).trim().to_owned(),
        });
    }
    Ok(output.stdout)
}

fn lower_output(path: &Path, flag: &str, only: Option<&str>) -> io::Result<std::process::Output> {
    let invoke = |mut cmd: Command, path: &Path| {
        if let Some(id) = only {
            cmd.args(["-spec-id", id]);
        }
        cmd.arg(flag).arg(path).output()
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

#[derive(Default)]
struct Report {
    rows: Vec<SpecResult>,
    missing_lower: bool,
}

impl Report {
    fn input_error(&mut self, id: String, message: String) {
        self.rows.push(SpecResult {
            id,
            ir_hash: None,
            ir_drift: None,
            expect: String::new(),
            verdict: "error".into(),
            elapsed_ms: 0,
            check_safety: false,
            conditional: false,
            obligations: vec![],
            assumptions: vec![],
            playback: None,
            error: Some(BuildError {
                stage: "input".into(),
                message,
            }),
        });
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
    fn load_programs(
        &mut self,
        path: &Path,
        mode: LowerMode,
        only: Option<&str>,
    ) -> Result<Vec<Vec<u8>>, String> {
        if mode == LowerMode::Spec && !is_spec(path) {
            if path.extension().is_none_or(|ext| ext != "json") {
                return Err("expected a .spec.json file, a directory, or a .json program".into());
            }
            return fs::read(path)
                .map(|p| vec![p])
                .map_err(|e| format!("read {}: {e}", path.display()));
        }
        let flag = mode.flag();
        let stdout = lower(path, flag, only.filter(|_| mode != LowerMode::Spec)).map_err(|e| {
            self.missing_lower |= e.not_found;
            e.message
        })?;
        if mode == LowerMode::Spec {
            return Ok(vec![stdout]);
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
                self.input_error(row.id, error);
            } else if let Some(program) = row.program {
                programs.push(program.get().as_bytes().to_vec());
            } else {
                return Err(format!("missing {flag} result for {}", row.id));
            }
        }
        Ok(programs)
    }

    fn to_markdown(&self) -> String {
        let mut md = String::from(
            "| spec | expect | verdict | result | ms |\n| --- | --- | --- | --- | ---: |\n",
        );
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
            let id = md_cell(&row.id);
            if row.expect.is_empty() {
                writeln!(md, "| {id} | | error | fail | |").unwrap();
            } else {
                writeln!(
                    md,
                    "| {id} | {} | {} | {result} | {} |",
                    row.expect, row.verdict, row.elapsed_ms
                )
                .unwrap();
            }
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
    let inputs = match cli.command {
        Some(CommandMode::Test { pattern }) => {
            let result = lower(&pattern, "-discover", None)
                .map_err(|e| e.message)
                .and_then(|out| {
                    serde_json::from_slice::<Vec<PathBuf>>(&out).map_err(|e| e.to_string())
                });
            match result {
                Ok(paths) => paths,
                Err(e) => {
                    report.input_error(pattern.display().to_string(), e);
                    vec![]
                }
            }
        }
        Some(CommandMode::Scan { package }) => vec![package],
        None => report.collect_inputs(cli.paths),
    };
    if inputs.is_empty() && report.rows.is_empty() {
        eprintln!("no input specs found");
        return ExitCode::from(2);
    }
    let timeout = Duration::from_secs(cli.timeout);
    let mut ids = HashSet::new();
    for path in inputs {
        let mode = if scan {
            LowerMode::Scan
        } else if discover && path.is_dir() {
            LowerMode::Harness
        } else {
            LowerMode::Spec
        };
        let programs = match report.load_programs(&path, mode, cli.only.as_deref()) {
            Ok(programs) => programs,
            Err(message) => {
                report.input_error(path.display().to_string(), message);
                continue;
            }
        };
        for raw in programs {
            let program = match vcgen::parse_program(&raw) {
                Ok(program) if !program.specs.is_empty() => program,
                Ok(_) => {
                    report.input_error(
                        path.display().to_string(),
                        "program contains no specs".into(),
                    );
                    continue;
                }
                Err(e) => {
                    report.input_error(path.display().to_string(), e.to_string());
                    continue;
                }
            };
            let ir = if cli.json.is_some() || cli.baseline.is_some() {
                match serde_json::from_slice(&raw) {
                    Ok(ir) => Some(ir),
                    Err(e) => {
                        report.input_error(path.display().to_string(), e.to_string());
                        continue;
                    }
                }
            } else {
                None
            };
            for (index, spec) in program.specs.iter().enumerate() {
                if cli.only.as_ref().is_some_and(|id| *id != spec.id) {
                    continue;
                }
                if !ids.insert(spec.id.clone()) {
                    report.input_error(
                        spec.id.clone(),
                        format!("{}: duplicate spec id {}", path.display(), spec.id),
                    );
                    continue;
                }
                let hash = match ir.as_ref().map(|ir| drift::ir_hash(ir, index)).transpose() {
                    Ok(hash) => hash,
                    Err(error) => {
                        report.input_error(spec.id.clone(), error.into());
                        continue;
                    }
                };
                let mut row = verify_spec(&program, spec, timeout, cli.raw_model, scan);
                if cli.playback && mode == LowerMode::Harness && row.verdict == "sat" {
                    row.playback = Some(playback::run_playback(&path, &program, spec, &row));
                }
                if let Some(current) = &hash
                    && let Some(previous) = baseline.get(&row.id)
                    && let Some(old) = &previous.ir_hash
                    && old != current
                {
                    row.ir_drift = Some(IrDrift {
                        previous_hash: old.clone(),
                        previous_verdict: previous.verdict.clone(),
                    });
                }
                row.ir_hash = hash;
                report.rows.push(row);
            }
        }
    }
    if let Some(id) = cli.only
        && ids.is_empty()
        && !report.rows.iter().any(|row| row.id == *id)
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
    let markdown = report.to_markdown();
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
        && (row.verdict != "error"
            || row
                .error
                .as_ref()
                .is_some_and(|e| matches!(e.stage.as_str(), "vc" | "encode")))
}

fn verify_spec(
    program: &Program,
    spec: &vcgen::ir::Spec,
    timeout: Duration,
    raw_model: bool,
    scan: bool,
) -> SpecResult {
    let start = Instant::now();
    let expect = expect_label(spec.expect);
    let mut result = SpecResult {
        id: spec.id.clone(),
        ir_hash: None,
        ir_drift: None,
        assumptions: vec![],
        conditional: false,
        expect: expect.into(),
        verdict: "error".into(),
        elapsed_ms: 0,
        check_safety: spec.check_safety,
        obligations: vec![],
        playback: None,
        error: None,
    };
    match generate(program, spec) {
        Err(e) => {
            result.error = Some(BuildError {
                stage: "vc".into(),
                message: e.to_string(),
            })
        }
        Ok(mut vc) => {
            for site in vc.call_assumptions.drain(..) {
                result.assumptions.push(ReportedAssumption {
                    kind: site.kind.into(),
                    implementor_limit: site.implementor_limit,
                    target: match site.target {
                        vcgen::CallTarget::Contract(id) => {
                            program.contract_targets[id.0 as usize].clone()
                        }
                        vcgen::CallTarget::Named(name) => name,
                    },
                    predicate: site.predicate,
                    location: site.origin.location(&program.files),
                });
            }
            result.conditional = !result.assumptions.is_empty();
            let cfg = EncoderConfig {
                check_safety: spec.check_safety,
            };
            let mut models = std::collections::BTreeMap::new();
            let mut included = Vec::new();
            match encode(&vc, cfg) {
                Err(e) => {
                    result.error = Some(BuildError {
                        stage: "encode".into(),
                        message: e.to_string(),
                    })
                }
                Ok(mut query) => {
                    let names = (!raw_model).then_some(program);
                    let outcome = if scan {
                        runner::run_safety_scan(&mut query, spec.expect, timeout, names)
                    } else {
                        run_with_model(&query, spec.expect, timeout, names)
                    };
                    result.verdict = verdict_label(&outcome.verdict);
                    if let Verdict::Error(reason) = outcome.verdict {
                        result.error = Some(BuildError {
                            stage: "solver".into(),
                            message: reason,
                        });
                    } else if let Some(message) = outcome.solver_note {
                        result.error = Some(BuildError {
                            stage: "solver".into(),
                            message,
                        });
                    } else if let Some(message) = outcome.witness_error {
                        result.verdict = "error".into();
                        result.error = Some(BuildError {
                            stage: "witness".into(),
                            message,
                        });
                    }
                    models = outcome.models;
                    included = outcome.obligations;
                }
            }
            for (i, ob) in vc.obligations.iter().enumerate() {
                let span = ob.origin.span;
                let model = models.remove(&ObligationId(i as u32));
                let predicate = match (&ob.kind, &vc.terms[ob.predicate.0 as usize].op) {
                    (ObligationKind::Postcondition, vcgen::term::TermOp::Raw(id))
                        if model.is_some() =>
                    {
                        Some(vc.raws[id.0 as usize].text.clone())
                    }
                    _ => None,
                };
                let report = ReportedObligation {
                    kind: obligation_kind_label(ob.kind).into(),
                    path: span
                        .and_then(|s| program.files.get(s.file.0 as usize))
                        .map(|f| f.path.clone()),
                    line: span.map(|s| s.line),
                    col: span.map(|s| s.col),
                    spec: ob
                        .origin
                        .spec
                        .as_ref()
                        .map(|s| format!("{}:{}", s.spec, s.field)),
                    model,
                    predicate,
                    included: included.contains(&ObligationId(i as u32)),
                };
                result.obligations.push(report);
            }
        }
    }
    result.elapsed_ms = start.elapsed().as_millis();
    result
}

fn obligation_kind_label(kind: ObligationKind) -> &'static str {
    match kind {
        ObligationKind::Trap(trap) => trap.as_str(),
        ObligationKind::LoopExhaustion => "loop_exhaustion",
        ObligationKind::Postcondition => "postcondition",
    }
}

fn expect_label(e: Expect) -> &'static str {
    match e {
        Expect::Sat => "sat",
        Expect::Unsat => "unsat",
        Expect::Error => "error",
        Expect::Vacuous => "vacuous",
    }
}

fn verdict_label(v: &Verdict) -> String {
    match v {
        Verdict::Sat => "sat".into(),
        Verdict::Unsat => "unsat".into(),
        Verdict::Vacuous => "vacuous".into(),
        Verdict::Timeout => "timeout".into(),
        Verdict::Unknown(r) => format!("unknown({r})"),
        Verdict::Error(_) => "error".into(),
    }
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
}
