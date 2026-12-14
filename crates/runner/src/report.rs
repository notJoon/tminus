use serde::{Deserialize, Serialize};

/// Escapes text for a Markdown table cell.
pub fn md_cell(text: &str) -> String {
    text.replace('\\', "\\\\")
        .replace('|', "\\|")
        .replace('\n', "<br>")
}

#[derive(Serialize, Deserialize)]
pub struct SpecResult {
    #[serde(default)]
    pub assumptions: Vec<ReportedAssumption>,
    #[serde(default)]
    pub conditional: bool,
    pub id: String,
    pub expect: String,
    pub verdict: String,
    pub elapsed_ms: u128,
    pub check_safety: bool,
    pub obligations: Vec<ReportedObligation>,
    pub error: Option<BuildError>,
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
    pub model: Option<std::collections::BTreeMap<String, String>>,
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
