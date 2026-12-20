//! Assemble and render CLI reports from completed verification rows.
use runner::report::{BuildError, IrDrift, ReportedObligation, SpecResult, md_cell};
use smtenc::predicate_preview;
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::io;
use std::time::Duration;

/// Projects a stage failure or timeout onto an existing `SpecResult` header.
pub(super) fn error_row(base: SpecResult, stage: &str, err: &io::Error) -> SpecResult {
    SpecResult {
        verdict: if err.kind() == io::ErrorKind::TimedOut {
            "timeout"
        } else {
            "error"
        }
        .into(),
        error: Some(BuildError {
            stage: stage.into(),
            message: err.to_string(),
        }),
        ..base
    }
}

/// Owns the accumulated verification rows and enforces unique row IDs
/// so every saved JSON report satisfies `runner::report::indexed` on reload.
#[derive(Default)]
pub(super) struct Report {
    rows: Vec<SpecResult>,
    row_ids: HashSet<String>,
}

pub(super) struct ScanSummary {
    pub total: Option<usize>,
    pub selected: Option<usize>,
    pub playback: bool,
}

impl Report {
    pub(super) fn all_passed(&self) -> bool {
        self.rows.iter().all(passes)
    }

    pub(super) fn to_json(&self) -> Vec<u8> {
        serde_json::to_vec_pretty(&self.rows).unwrap()
    }

    pub(super) fn sort_for_scan(&mut self) {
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
        for row in &mut self.rows {
            row.obligations.sort_by_key(priority);
        }
        self.rows
            .sort_by_key(|r| r.obligations.first().map_or(2, priority));
    }

    fn unique_row_id(&mut self, preferred: String) -> String {
        if self.row_ids.insert(preferred.clone()) {
            return preferred;
        }
        (2..)
            .map(|n| format!("{preferred}#{n}"))
            .find(|candidate| self.row_ids.insert(candidate.clone()))
            .expect("unbounded duplicate suffix sequence")
    }

    pub(super) fn push_unrun(
        &mut self,
        id: String,
        stage: &str,
        err: &io::Error,
        elapsed: Option<Duration>,
    ) {
        let base = SpecResult {
            id: self.unique_row_id(id),
            elapsed_ms: elapsed.map_or(0, |d| d.as_millis()),
            ..Default::default()
        };
        self.rows.push(error_row(base, stage, err));
    }

    pub(super) fn input_error(&mut self, id: String, message: String) {
        self.push_unrun(id, "input", &io::Error::other(message), None);
    }

    pub(super) fn push_verified(
        &mut self,
        row: SpecResult,
        baseline: &BTreeMap<String, SpecResult>,
    ) {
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

    pub(super) fn to_markdown(&self, scanned: Option<ScanSummary>, timeout_secs: u64) -> String {
        let scan = scanned.is_some();
        let mut md = String::from(if scan {
            "| spec | expect | verdict | result | obligations | ms |\n| --- | --- | --- | --- | ---: | ---: |\n"
        } else {
            "| spec | expect | verdict | result | ms |\n| --- | --- | --- | --- | ---: |\n"
        });
        let (mut pass, mut fail, mut timeout, mut error) = (0, 0, 0, 0);
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for row in &self.rows {
            let result = if passes(row) {
                pass += 1;
                "pass"
            } else {
                match row.verdict.as_str() {
                    "timeout" => {
                        timeout += 1;
                        "timeout"
                    }
                    "error" => {
                        error += 1;
                        "error"
                    }
                    _ => {
                        fail += 1;
                        "fail"
                    }
                }
            };
            // Rows without an expectation never ran, so omit elapsed time.
            let ran = !row.expect.is_empty();
            let mut cells = vec![
                md_cell(&row.id),
                row.expect.clone(),
                row.verdict.clone(),
                result.into(),
            ];
            if scan {
                if let Some((key, position)) = scan_error(row) {
                    groups
                        .entry(key)
                        .or_default()
                        .push((row.id.as_str(), position));
                }
                let failed = matches!(row.verdict.as_str(), "error" | "timeout");
                cells.push(if row.obligations.is_empty() && failed {
                    "-".into()
                } else {
                    let mut first_site = distinct_sites();
                    row.obligations
                        .iter()
                        .filter(|ob| first_site(ob))
                        .count()
                        .to_string()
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
            if row.receiver_has_unexported_fields {
                details.push("The symbolic receiver contains unexported fields. Reachability through the public API has not been checked.".into());
            }
            if let Some(drift) = &row.ir_drift {
                details.push(if drift.previous_verdict == row.verdict {
                    "covered code changed, verdict unchanged".into()
                } else {
                    format!(
                        "covered code changed, verdict {} → {}",
                        md_cell(&drift.previous_verdict),
                        row.verdict
                    )
                });
            }
            if row.verdict == "timeout" && row.playback.is_none() {
                let stage = row.error.as_ref().map_or("solver", |e| e.stage.as_str());
                details.push(format!("{stage}: timed out within the --timeout {timeout_secs}s per-spec budget, which also covers discovery and lowering"));
            } else if let Some(e) = &row.error {
                let group = scan_error(row).and_then(|(key, _)| groups.get_mut(&key));
                match group {
                    Some(names) if names[0].0 != row.id => {}
                    Some(names) if names.len() > 1 => {
                        names[1..].sort_unstable();
                        details.push(format!(
                            "{}: {}\n\nalso: {}",
                            e.stage,
                            e.message,
                            names[1..]
                                .iter()
                                .map(|(name, pos)| match pos {
                                    Some(pos) => format!("{name} ({pos})"),
                                    None => name.to_string(),
                                })
                                .collect::<Vec<_>>()
                                .join(", ")
                        ));
                    }
                    _ => details.push(format!("{}: {}", e.stage, e.message)),
                }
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
            let input_positions: BTreeMap<_, _> = row
                .input_order
                .iter()
                .enumerate()
                .map(|(i, name)| (input_name(name), i))
                .collect();
            let mut first_site = distinct_sites();
            for ob in &row.obligations {
                let Some(model) = &ob.model else {
                    continue;
                };
                if scan && !first_site(ob) {
                    continue;
                }
                let (kind, location) = match (&ob.path, ob.line, ob.col) {
                    (Some(path), Some(line), Some(col))
                        if ob.spec.is_none() || ob.kind != "postcondition" =>
                    {
                        let kind = if ob.kind == "postcondition" {
                            "assertion"
                        } else {
                            &ob.kind
                        };
                        (kind, format!("{path}:{line}:{col}"))
                    }
                    _ => (
                        ob.kind.as_str(),
                        ob.spec
                            .as_deref()
                            .unwrap_or("<unknown>")
                            .trim_start_matches(&format!("{}:", row.id))
                            .to_owned(),
                    ),
                };
                let mut detail = match &ob.predicate {
                    Some(text) if kind != "assertion" => {
                        format!("failed {kind}: {} ({location})", predicate_preview(text))
                    }
                    _ => format!("failed {kind} at {location}"),
                };
                if !model.is_empty() {
                    let mut values: Vec<_> = model
                        .iter()
                        .filter(|(name, value)| {
                            let local = name.trim_start_matches('*');
                            let prefix = &name[..name.len() - local.len()];
                            model.get(&format!("{prefix}input {local}")) != Some(*value)
                        })
                        .collect();
                    values.sort_by_key(|(name, _)| {
                        let key = input_name(name);
                        (
                            input_positions.get(key).copied().unwrap_or(usize::MAX),
                            name.starts_with("post_"),
                        )
                    });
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
        write!(
            md,
            "\n{pass} pass, {fail} fail, {timeout} timeout, {error} error"
        )
        .unwrap();
        if scanned.as_ref().is_some_and(|summary| summary.playback) {
            let spurious = self
                .rows
                .iter()
                .filter_map(|row| row.playback.as_ref())
                .filter(|result| result.status == "spurious")
                .count();
            write!(md, ", {spurious} spurious playback").unwrap();
        }
        md.push('\n');
        if let Some(summary) = scanned {
            if self
                .rows
                .iter()
                .all(|row| row.verdict == "error" || row.expect.is_empty())
            {
                md.push_str("No function could be checked. ");
            }
            if let Some(total) = summary.total {
                md.push_str("Scanned ");
                if let Some(selected) = summary.selected {
                    write!(md, "{selected} of ").unwrap();
                }
                write!(
                    md,
                    "{total} exported functions; only exported functions and methods are scanned. "
                )
                .unwrap();
            } else {
                md.push_str("Exported functions and methods are scanned; ");
            }
            md.push_str("Use VerifyXxx Go harnesses for internal code.\n");
        }
        md
    }
}

fn scan_error(row: &SpecResult) -> Option<((&str, &str), Option<&str>)> {
    let e = row.error.as_ref()?;
    if row.verdict != "error" {
        return None;
    }
    let message = e
        .message
        .strip_prefix("func ")
        .and_then(|context| context.split_once(": "))
        .map_or(e.message.as_str(), |(_, rest)| rest);
    let mut reason = message;
    let mut location = None;
    if let Some((position, rest)) = message.split_once(": ") {
        let mut parts = position.rsplitn(3, ':');
        if parts.next().and_then(|n| n.parse::<usize>().ok()).is_some()
            && parts.next().and_then(|n| n.parse::<usize>().ok()).is_some()
            && parts.next().is_some()
        {
            reason = rest;
            location = Some(position);
        }
    }
    if let Some((base, _)) = reason
        .strip_suffix(')')
        .and_then(|s| s.rsplit_once(" (reached via "))
    {
        reason = base;
    }
    Some(((&e.stage, reason), location))
}

fn distinct_sites<'a>() -> impl FnMut(&'a ReportedObligation) -> bool {
    let mut seen = HashSet::new();
    move |ob| {
        (ob.path.is_none() && ob.line.is_none() && ob.col.is_none())
            || seen.insert((&ob.kind, &ob.path, ob.line, ob.col, &ob.spec))
    }
}

fn input_name(name: &str) -> &str {
    name.strip_suffix(" (type tag)")
        .or_else(|| name.strip_suffix(" (payload)"))
        .unwrap_or(name)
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

/// `expect: "error"` means the spec could not be built, never that the solver or
/// witness extraction failed on a query that was built.
fn passes(row: &SpecResult) -> bool {
    !row.expect.is_empty()
        && row.expect == row.verdict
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
    fn a_row_without_an_expectation_cannot_pass() {
        assert!(!super::passes(&super::SpecResult::default()));
    }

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

    fn scan_errors() -> super::Report {
        let mut report = super::Report::default();
        for (line, name) in [(1, "A.M"), (2, "A.Z"), (3, "A.N")] {
            let message = format!(
                "func {name}: example.go:{line}:2: unsupported input (reached via {name} → Helper)"
            );
            report.push_unrun(name.into(), "lower", &std::io::Error::other(message), None);
        }
        report
    }

    #[test]
    fn diagnostics_scan_groups() {
        let report = scan_errors();
        let md = report.to_markdown(
            Some(super::ScanSummary {
                total: Some(report.rows.len()),
                selected: None,
                playback: false,
            }),
            5,
        );
        assert!(
            md.contains("also: A.N (example.go:3:2), A.Z (example.go:2:2)"),
            "{md}"
        );
        assert_eq!(md.matches("unsupported input").count(), 1);
        assert_eq!(
            report
                .to_markdown(None, 5)
                .matches("unsupported input")
                .count(),
            3
        );
    }

    #[test]
    fn groups_unsupported_sites_by_reason() {
        let mut report = super::Report::default();
        for (line, name) in [(1, "A"), (2, "B"), (3, "C")] {
            let msg = format!("example.go:{line}:2: unsupported construct reached: external call");
            report.push_unrun(
                name.into(),
                "unsupported",
                &std::io::Error::other(msg),
                None,
            );
        }
        let md = report.to_markdown(
            Some(super::ScanSummary {
                total: Some(3),
                selected: None,
                playback: false,
            }),
            5,
        );
        assert_eq!(
            md.matches("unsupported construct reached: external call")
                .count(),
            1
        );
        assert!(
            md.contains("also: B (example.go:2:2), C (example.go:3:2)"),
            "{md}"
        );
    }

    #[test]
    fn scan_playback_summary_counts_recorded_statuses() {
        let mut report = super::Report::default();
        let markdown = |report: &super::Report, playback| {
            report.to_markdown(
                Some(super::ScanSummary {
                    total: None,
                    selected: None,
                    playback,
                }),
                5,
            )
        };
        assert!(!markdown(&report, false).contains("spurious"));
        assert!(
            markdown(&report, true)
                .contains("0 pass, 0 fail, 0 timeout, 0 error, 0 spurious playback\n")
        );
        for status in [
            "spurious",
            "reproduced",
            "skipped",
            "timeout",
            "error",
            "spurious",
        ] {
            report.rows.push(super::SpecResult {
                verdict: "sat".into(),
                expect: "unsat".into(),
                playback: Some(runner::report::PlaybackResult {
                    status: status.into(),
                    detail: "recorded result".into(),
                }),
                ..Default::default()
            });
        }
        let md = markdown(&report, true);
        assert!(
            md.contains("6 fail, 0 timeout, 0 error, 2 spurious playback"),
            "{md}"
        );
        let rows: Vec<super::SpecResult> = serde_json::from_slice(&report.to_json()).unwrap();
        assert!(rows.iter().all(|row| row.verdict == "sat"));
        assert!(!report.all_passed());
    }

    #[test]
    fn diagnostics_scan_summary() {
        let report = scan_errors();
        let md = report.to_markdown(
            Some(super::ScanSummary {
                total: Some(report.rows.len()),
                selected: None,
                playback: false,
            }),
            5,
        );
        assert!(md.ends_with("No function could be checked. Scanned 3 exported functions; only exported functions and methods are scanned. Use VerifyXxx Go harnesses for internal code.\n"), "{md}");
    }

    #[test]
    fn formats_only_negative_integer_literals() {
        assert_eq!(model_value("(- 10)"), "-10");
        assert_eq!(model_value("(- (/ 1 2))"), "(- (/ 1 2))");
    }

    #[test]
    fn hides_only_unchanged_input_locals() {
        let row = serde_json::from_value(serde_json::json!({
            "id":"Example", "expect":"sat", "verdict":"sat", "elapsed_ms":0, "check_safety":true,
            "obligations":[{"kind":"postcondition", "included":true, "model":{
                "input k":"0", "k":"0", "input n":"0", "n":"1",
                "**input p":"2", "**p":"2", "*input q":"3", "*q":"4"
            }}], "error":null
        }))
        .unwrap();
        let mut report = super::Report::default();
        report.rows.push(row);
        let md = report.to_markdown(None, 5);
        assert!(md.contains("    input k = 0") && md.contains("    n = 1"));
        assert!(!md.contains("    k = 0"), "{md}");
        assert!(md.contains("    **input p = 2") && md.contains("    *q = 4"));
        assert!(!md.contains("    **p = 2"), "{md}");
    }

    #[test]
    fn solver_timeout_names_stage_and_budget() {
        let mut report = super::Report::default();
        report.rows.push(super::SpecResult {
            verdict: "timeout".into(),
            ..Default::default()
        });
        let md = report.to_markdown(None, 7);
        assert!(md.contains("solver: timed out within the --timeout 7s per-spec budget, which also covers discovery and lowering"), "{md}");
    }

    #[test]
    fn scan_counts_and_displays_distinct_sites() {
        let mut obligations = Vec::new();
        for (line, spec, model) in [
            (Some(3), "a", None),
            (Some(3), "a", Some("first")),
            (Some(3), "a", Some("repeat")),
            (Some(3), "b", Some("other")),
            (None, "a", Some("one")),
            (None, "a", Some("two")),
        ] {
            obligations.push(
                serde_json::from_value(serde_json::json!({
                    "kind":"bounds", "included":true, "line":line, "spec":spec,
                    "model":model.map(|v| serde_json::json!({"x":v}))
                }))
                .unwrap(),
            );
        }
        let mut report = super::Report::default();
        report.rows.push(super::SpecResult {
            id: "Example".into(),
            expect: "unsat".into(),
            verdict: "sat".into(),
            obligations,
            ..Default::default()
        });
        let md = report.to_markdown(
            Some(super::ScanSummary {
                total: Some(report.rows.len()),
                selected: None,
                playback: false,
            }),
            5,
        );
        assert!(md.contains("| Example | unsat | sat | fail | 4 |"), "{md}");
        assert_eq!(md.matches("failed bounds at").count(), 4);
        assert!(md.contains("x = first") && !md.contains("x = repeat"));
    }

    #[test]
    fn raw_payloads_follow_parameter_order() {
        let mut report = super::Report::default();
        report.rows.push(serde_json::from_value(serde_json::json!({
            "id":"Example", "expect":"sat", "verdict":"sat", "elapsed_ms":0, "check_safety":true,
            "input_order":["input z (type tag)", "input a"],
            "obligations":[{"kind":"postcondition", "included":true, "model":{
                "input z (payload)":"2", "input z (type tag)":"1", "input a":"3"
            }}], "error":null
        })).unwrap());
        let md = report.to_markdown(None, 5);
        let next = md.find("input a =").unwrap();
        assert!(md.find("input z (payload) =").unwrap() < next, "{md}");
        assert!(md.find("input z (type tag) =").unwrap() < next, "{md}");
    }
}
