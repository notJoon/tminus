use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{collections::BTreeMap, fs, path::Path};

pub fn indexed<T: DeserializeOwned>(
    path: &Path,
    id: impl Fn(&T) -> &str,
) -> Result<BTreeMap<String, T>, Box<dyn std::error::Error>> {
    let rows: Vec<T> =
        serde_json::from_slice(&fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)
            .map_err(|e| format!("{}: invalid JSON report: {e}", path.display()))?;
    let mut map = BTreeMap::new();
    for row in rows {
        let key = id(&row).to_owned();
        if key.is_empty() || map.insert(key.clone(), row).is_some() {
            return Err(format!("{}: empty or duplicate ID {key:?}", path.display()).into());
        }
    }
    Ok(map)
}

/// Escapes text for a Markdown table cell.
pub fn md_cell(text: &str) -> String {
    text.replace('\\', "\\\\")
        .replace('|', "\\|")
        .replace('\n', "<br>")
}

#[derive(Default, Serialize, Deserialize)]
pub struct SpecResult {
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub receiver_has_unexported_fields: bool,
    #[serde(default)]
    pub assumptions: Vec<ReportedAssumption>,
    #[serde(default)]
    pub conditional: bool,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ir_hash: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ir_drift: Option<IrDrift>,
    pub expect: String,
    pub verdict: String,
    pub elapsed_ms: u128,
    /// Worker-relative start time of the active stage when the parent killed the worker.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_stage_started_ms: Option<u128>,
    pub check_safety: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub input_order: Vec<String>,
    /// Available after VC generation, even if the worker times out before serializing details.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub generated_obligation_count: Option<usize>,
    pub obligations: Vec<ReportedObligation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub playback: Option<PlaybackResult>,
    pub error: Option<BuildError>,
}

#[derive(Serialize, Deserialize)]
pub struct PlaybackResult {
    pub status: String,
    pub detail: String,
}

#[derive(Serialize, Deserialize)]
pub struct IrDrift {
    pub previous_hash: String,
    pub previous_verdict: String,
}

#[derive(Serialize, Deserialize)]
pub struct ReportedObligation {
    pub kind: String,
    pub path: Option<String>,
    pub line: Option<u32>,
    pub col: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub predicate: Option<String>,
    pub included: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model: Option<BTreeMap<String, String>>,
}

#[derive(Serialize, Deserialize)]
pub struct BuildError {
    pub stage: String,
    pub message: String,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
pub struct ReportedAssumption {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub implementor_limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub predicate: Option<String>,
    pub kind: String,
    pub target: String,
    pub location: String,
}
