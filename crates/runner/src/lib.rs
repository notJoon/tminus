//! Runs an SmtQuery on Z3 and reports a SolverOutcome.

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
