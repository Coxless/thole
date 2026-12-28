//! Shared building blocks of the thole crates: scalar traits, error types,
//! tolerances, and IR-generated foundational numerical kernels.
//!
//! # Proofs
//!
//! The kernels re-exported from `generated` are generated from the minimal
//! zero-dependency Lean 4 DAG IR in `ir/` (`TholeIR/Modules.lean`). See
//! `ir/TholeIR/Proofs.lean` for `poly_horner_spec`, `sum_naive_spec`,
//! `sum_lanes4_spec`, `sign_change_spec`, and `sign_change_or_zero_spec` (all
//! zero `sorry`).
//!
//! - **Proved**: exact `Int` algebraic specifications for Horner evaluation,
//!   naive/4-lane summation, and sign-change predicates.
//! - **Tested**: reference-value and edge-case tests in `tests/kernels.rs` and
//!   `lake exe thole-ir --check`.
//! - **Assumed**: `TholeIR/CodegenRust.lean` (TCB), `rustc`/LLVM, CPU
//!   instructions, and unproved floating-point roundoff bounds.
//! - **Out of scope**: `NaN`/`Inf`/overflow semantics beyond unit tests and
//!   GPU/SIMD intrinsics.

mod generated;
mod tolerance;

pub use generated::{
    chebyshev_eval, poly_horner, poly_horner_fma, sign_change, sign_change_or_zero, sum_lanes4,
    sum_naive, sum_neumaier, sum_neumaier_lanes4,
};
pub use tolerance::Tolerance;
