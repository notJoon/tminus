use runner::report::SpecResult;
use serde::{Deserialize, de::DeserializeOwned};
use std::collections::{BTreeMap, BTreeSet};
use std::{env, fs, path::Path};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Bag = BTreeMap<(String, String), i64>;
const STATES: [&str; 6] = [
    "regenerated",
    "verdict_only",
    "mismatch",
    "unsupported",
    "timeout",
    "missing",
];

#[derive(Deserialize)]
struct Baseline {
    id: String,
    actual: String,
    check_safety: bool,
    obligations: Vec<BaselineObligation>,
}
#[derive(Deserialize)]
struct BaselineObligation {
    kind: String,
    location: String,
}
#[derive(Deserialize)]
struct LowerStatus {
    id: String,
    status: String,
    stage: String,
    message: String,
}

fn indexed<T: DeserializeOwned>(
    path: &Path,
    id: impl Fn(&T) -> &str,
) -> Result<BTreeMap<String, T>> {
    let rows: Vec<T> =
        serde_json::from_slice(&fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)
            .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut map = BTreeMap::new();
    for row in rows {
        let key = id(&row).to_owned();
        if key.is_empty() || map.insert(key.clone(), row).is_some() {
            return Err(format!("{}: empty or duplicate ID {key:?}", path.display()).into());
        }
    }
    Ok(map)
}

fn obligations(base: &Baseline, new: &SpecResult) -> (bool, String) {
    if !base.check_safety {
        return (true, "baseline safety off".into());
    }
    let mut delta = Bag::new();
    for ob in &base.obligations {
        *delta
            .entry((ob.kind.clone(), ob.location.clone()))
            .or_default() -= 1;
    }
    for ob in new
        .obligations
        .iter()
        .filter(|o| o.included && o.kind != "postcondition")
    {
        let loc = match (&ob.path, ob.line) {
            (Some(p), Some(n)) => format!("{p}:{n}"),
            _ => "<unknown>".into(),
        };
        *delta.entry((ob.kind.clone(), loc)).or_default() += 1;
    }
    let mut kinds = BTreeMap::<String, (i64, i64)>::new();
    for ((kind, _), n) in delta {
        if n != 0 {
            let counts = kinds.entry(kind).or_default();
            if n < 0 { counts.0 += n } else { counts.1 += n }
        }
    }
    if kinds.is_empty() {
        return (true, format!("{} matched", base.obligations.len()));
    }
    let mut diffs = Vec::new();
    for (kind, (lost, gained)) in kinds {
        if lost < 0 {
            diffs.push(format!("{kind} {lost}"))
        }
        if gained > 0 {
            diffs.push(format!("{kind} +{gained}"))
        }
    }
    (false, diffs.join(", "))
}

#[derive(Default)]
struct Report {
    details: String,
    extras: String,
    counts: Vec<(String, [usize; 6])>,
    causes: BTreeMap<String, usize>,
}

fn row(out: &mut String, cells: &[&str]) {
    out.push('|');
    for cell in cells {
        out.push(' ');
        out.push_str(
            &cell
                .replace('\\', "\\\\")
                .replace('|', "\\|")
                .replace('\n', "<br>"),
        );
        out.push_str(" |")
    }
    out.push('\n');
}

impl Report {
    fn compare(
        &mut self,
        dir: &Path,
        suite: &str,
        status_path: &Path,
        verify_path: &Path,
    ) -> Result<()> {
        if self.counts.iter().any(|(name, _)| name == suite) {
            return Err(format!("duplicate suite {suite}").into());
        }
        let base = indexed(&dir.join(suite).join("results.json"), |b: &Baseline| &b.id)?;
        let lower = indexed(status_path, |s: &LowerStatus| &s.id)?;
        let verify = indexed(verify_path, |r: &SpecResult| &r.id)?;
        for s in lower.values() {
            if !matches!(s.status.as_str(), "lowered" | "unsupported" | "error")
                || !matches!(s.stage.as_str(), "load" | "select" | "lower" | "check")
            {
                return Err(format!("{}: invalid lowering status/stage", s.id).into());
            }
            if s.status != "lowered" && verify.contains_key(&s.id) {
                return Err(format!("{}: verifier result after failed lowering", s.id).into());
            }
        }
        let mut counts = [0; 6];
        for (id, b) in &base {
            let new = verify.get(id);
            let mut comparison = String::from("-");
            let mut blocker = None;
            let state = match (lower.get(id), new) {
                (Some(s), _) if s.status != "lowered" => {
                    blocker = Some((s.stage.as_str(), s.message.as_str()));
                    "unsupported"
                }
                (Some(_), Some(r)) => {
                    let (equal, desc) = obligations(b, r);
                    comparison = desc;
                    if b.check_safety != r.check_safety {
                        comparison +=
                            &format!(", check_safety {} → {}", b.check_safety, r.check_safety);
                    }
                    if let Some(e) = &r.error {
                        blocker = Some((&e.stage, &e.message));
                        "unsupported"
                    } else if r.verdict == "timeout" {
                        blocker = Some(("solver", "timeout"));
                        "timeout"
                    } else if r.verdict != b.actual {
                        "mismatch"
                    } else if !equal {
                        "verdict_only"
                    } else {
                        "regenerated"
                    }
                }
                _ => {
                    blocker = Some((
                        "missing",
                        if lower.contains_key(id) {
                            "verifier result absent"
                        } else {
                            "lowering status absent"
                        },
                    ));
                    "missing"
                }
            };
            let message = if let Some((stage, msg)) = blocker {
                let mut cause = msg;
                while let Some((prefix, rest)) = cause.split_once(": ") {
                    if !(prefix.starts_with("func ")
                        || prefix.starts_with("type-check ")
                        || prefix.starts_with("spec ")
                        || prefix.ends_with(']')
                        || prefix
                            .rsplit(':')
                            .next()
                            .is_some_and(|n| n.parse::<u32>().is_ok()))
                    {
                        break;
                    }
                    cause = rest;
                }
                *self.causes.entry(format!("{stage}: {cause}")).or_default() += 1;
                format!("{stage}: {msg}")
            } else {
                String::new()
            };
            counts[STATES.iter().position(|s| *s == state).unwrap()] += 1;
            row(
                &mut self.details,
                &[
                    suite,
                    id,
                    state,
                    &b.actual,
                    new.map_or("-", |r| &r.verdict),
                    &comparison,
                    &message,
                ],
            );
        }
        for id in lower.keys().chain(verify.keys()).collect::<BTreeSet<_>>() {
            if !base.contains_key(id) {
                row(&mut self.extras, &[suite, id]);
            }
        }
        self.counts.push((suite.into(), counts));
        Ok(())
    }

    fn markdown(&self) -> String {
        let mut out = format!(
            "# Source regeneration\n\n| Suite | ID | Status | Baseline | New | Obligations | First blocker |\n|---|---|---|---|---|---|---|\n{}",
            self.details
        );
        if !self.extras.is_empty() {
            out += &format!(
                "\n## Extra IDs\n\n| Suite | ID |\n|---|---|\n{}",
                self.extras
            );
        }
        out += "\n## Summary\n\n| Suite | regenerated | verdict_only | mismatch | unsupported | timeout | missing |\n|---|---:|---:|---:|---:|---:|---:|\n";
        let mut total = [0; 6];
        for (_, counts) in &self.counts {
            for (i, count) in counts.iter().enumerate() {
                total[i] += count
            }
        }
        for (suite, counts) in self
            .counts
            .iter()
            .map(|(s, c)| (s.as_str(), c))
            .chain([("Total", &total)])
        {
            out += &format!(
                "| {suite} | {} |\n",
                counts
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(" | ")
            );
        }
        out += "\n## First blockers\n\n| Cause | Count |\n|---|---:|\n";
        let mut causes: Vec<_> = self.causes.iter().collect();
        causes.sort_by_key(|(cause, n)| (std::cmp::Reverse(**n), *cause));
        for (cause, n) in causes {
            row(&mut out, &[cause, &n.to_string()])
        }
        out
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() < 4 || !(args.len() - 1).is_multiple_of(3) {
        return Err("usage: tminus-compare BASELINE SUITE STATUS.json VERIFY.json [SUITE STATUS.json VERIFY.json ...]".into());
    }
    let mut report = Report::default();
    for parts in args[1..].as_chunks::<3>().0 {
        report.compare(
            Path::new(&args[0]),
            &parts[0],
            Path::new(&parts[1]),
            Path::new(&parts[2]),
        )?
    }
    print!("{}", report.markdown());
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compares_fixture_by_id() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testdata/migration");
        let mut report = Report::default();
        report
            .compare(
                &dir,
                "sample",
                &dir.join("status.json"),
                &dir.join("verify.json"),
            )
            .unwrap();
        let md = report.markdown();
        for (id, status) in [
            ("same", "regenerated"),
            ("diff", "verdict_only"),
            ("wrong", "mismatch"),
            ("blocked", "unsupported"),
            ("late", "timeout"),
            ("absent", "missing"),
        ] {
            assert!(
                md.contains(&format!("| sample | {id} | {status} |")),
                "{md}"
            );
        }
        assert!(md.contains("bounds -1") && md.contains("check_safety true → false"));
        assert!(md.contains("| sample | extra |"));
    }
}
