use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize)]
pub struct SpecResult {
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
    pub included: bool,
}

#[derive(Serialize, Deserialize)]
pub struct BuildError {
    pub stage: String,
    pub message: String,
}
