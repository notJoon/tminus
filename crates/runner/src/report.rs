use serde::{Deserialize, Serialize};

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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_unavailable: Option<String>,
    pub obligations: Vec<ReportedObligation>,
    pub error: Option<BuildError>,
}

#[derive(Serialize, Deserialize)]
pub struct ReportedObligation {
    pub kind: String,
    pub path: Option<String>,
    pub line: Option<u32>,
    pub col: Option<u32>,
    pub included: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model: Option<std::collections::BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub location: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub struct BuildError {
    pub stage: String,
    pub message: String,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
pub struct ReportedAssumption {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub predicate: Option<String>,
    pub kind: String,
    pub target: String,
    pub location: String,
}
