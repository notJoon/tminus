//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

use std::time::Duration;

use smtenc::EncoderConfig;
use vcgen::ir::Expect;
use vcgen::{AssumptionId, ObligationId};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    Unsat,
    /// Keeps `get_reason_unknown()` verbatim.
    Unknown(String),
    /// Only an explicit solver timeout.
    Timeout,
    /// Load failure such as a wrong sort or an undeclared symbol.
    Error(String),
}

/// Result of one query, collected in spec input order.
#[derive(Debug)]
pub struct SolverOutcome {
    pub spec: String,
    pub verdict: Verdict,
    pub expected: Expect,
    pub obligations: Vec<ObligationId>,
    pub assumptions: Vec<AssumptionId>,
    pub config: EncoderConfig,
    pub raw_smt: bool,
    pub elapsed: Duration,
}

#[cfg(test)]
mod tests {
    // Smoke test that libz3 links and loads SMT-LIB text.
    #[test]
    fn z3_loads_smtlib() {
        let s = z3::Solver::new();
        s.load_smtlib2("(declare-const x Int) (assert (> x 0))")
            .unwrap();
        assert_eq!(s.check(), z3::SatResult::Sat);
    }
}
