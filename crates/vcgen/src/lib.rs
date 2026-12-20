//! Symbolically executes a validated [`tminus_ir::CheckedProgram`] spec harness into
//! [`tminus_ir::VerificationConditions`].
//!
//! # Example
//!
//! ```no_run
//! let raw = std::fs::read("program.json").unwrap();
//! let program = tminus_ir::parse_program(&raw).unwrap();
//! let vc = vcgen::generate(&program, 0).unwrap();
//! println!("generated {} obligations", vc.obligations.len());
//! ```

macro_rules! invalid_ir {
    ($($tt:tt)*) => {
        Err($crate::VcError::Ir(tminus_ir::IrError::InvalidIr(format!($($tt)*))))
    };
}

macro_rules! unsupported {
    ($($tt:tt)*) => {
        Err($crate::VcError::Unsupported(format!($($tt)*)))
    };
}

mod call;
mod eval;
mod exec;
mod slice;
mod state;
mod term;
mod value;

pub use exec::{generate, generate_for_replay};

use tminus_ir::IrError;
use tminus_ir::ir::{Program, Type, TypeId};
use tminus_ir::term::Ty;

/// Errors produced while symbolically executing a spec harness.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum VcError {
    /// An IR structural or version invariant failed.
    #[error(transparent)]
    Ir(#[from] IrError),
    /// The harness uses a Go or spec feature not supported by VC generation.
    #[error("unsupported feature: {0}")]
    Unsupported(String),
    /// The OS failed to allocate the dedicated execution thread stack.
    #[error("allocate execution stack: {0}")]
    ExecutionStack(String),
}

pub(crate) fn at<'v, T>(v: &'v [T], id: u32, what: &str) -> Result<&'v T, VcError> {
    v.get(id as usize).ok_or_else(|| out_of_range(id, what))
}

pub(crate) fn at_mut<'v, T>(v: &'v mut [T], id: u32, what: &str) -> Result<&'v mut T, VcError> {
    v.get_mut(id as usize).ok_or_else(|| out_of_range(id, what))
}

fn out_of_range(id: u32, what: &str) -> VcError {
    IrError::InvalidIr(format!("{what} {id} out of range")).into()
}

/// Lowers a scalar or 1D scalar-array IR type into its symbolic [`Ty`].
pub(crate) fn term_ty(program: &Program, id: TypeId) -> Result<Ty, VcError> {
    match program.underlying(id)? {
        Type::Array { elem, .. } => {
            let element = program.underlying(*elem)?;
            if matches!(element, Type::Array { .. } | Type::External { .. }) {
                return unsupported!("array element {element:?}");
            }
            Ok(Ty::Array {
                index: Box::new(Ty::MathInt),
                elem: Box::new(term_ty(program, *elem)?),
            })
        }
        source => scalar_ty(source, id),
    }
}

pub(crate) fn scalar_ty(source: &Type, id: TypeId) -> Result<Ty, VcError> {
    match source {
        Type::Int { bits, signed } => Ok(Ty::Int {
            bits: *bits,
            signed: *signed,
        }),
        Type::External { name } if name == "func" => Ok(Ty::Sort(format!("Func_{}", id.0))),
        Type::External { .. } => Ok(Ty::Sort(format!("Ext_{}", id.0))),
        Type::String => Ok(Ty::Str),
        Type::Bool => Ok(Ty::Bool),
        other => unsupported!("type {other:?}"),
    }
}
