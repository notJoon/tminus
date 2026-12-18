//! Verification report types and the solver API used by existing runner clients.

pub mod report;

pub use smtsolve::{
    CliScript, ScriptError, SolverOutcome, Verdict, Z3_PARAMS, check_body, run, run_safety_scan,
    run_with_model, split_cli_script,
};
