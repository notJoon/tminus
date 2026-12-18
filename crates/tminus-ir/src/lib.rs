//! Shared IR wire schema, static validator, symbolic term DAG, and verification-condition types.
//!
//! # Example
//!
//! ```no_run
//! let bytes = std::fs::read("program.json").unwrap();
//! let program = tminus_ir::parse_program(&bytes).unwrap();
//! println!("loaded {} specs", program.specs.len());
//! ```

macro_rules! id {
    ($($(#[$meta:meta])* $name:ident),* $(,)?) => {$(
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize)]
        #[serde(transparent)]
        pub struct $name(pub u32);

        impl $name {
            /// Returns the zero-based table index for this identifier.
            pub const fn index(self) -> usize {
                self.0 as usize
            }
        }
    )*};
}

macro_rules! invalid_ir {
    ($($tt:tt)*) => {
        Err($crate::IrError::InvalidIr(format!($($tt)*)))
    };
}

pub mod ir;
pub mod term;
pub mod vc;

mod validate;

pub use validate::{CheckedProgram, parse_program, validate};
pub use vc::*;

/// Errors produced while parsing or statically validating an IR [`ir::Program`].
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum IrError {
    /// The JSON wire version does not match [`ir::VERSION`].
    #[error(
        "unsupported IR version {0}; regenerate the program from its suite spec with tminus-lower"
    )]
    UnsupportedVersion(u32),
    /// The JSON failed to parse or violated an IR structural invariant.
    #[error("invalid IR: {0}")]
    InvalidIr(String),
}

pub(crate) fn at<'v, T>(v: &'v [T], id: u32, what: &str) -> Result<&'v T, IrError> {
    v.get(id as usize)
        .ok_or_else(|| IrError::InvalidIr(format!("{what} {id} out of range")))
}
