//! IR-generated foundational numerical kernels (`ir/TholeIR/Modules.lean`).
//!
//! Regenerate with `cd ir && lake exe thole-ir`.

#[rustfmt::skip]
#[allow(unused_parens)]
mod kernels;

pub use kernels::{
    chebyshev_eval, poly_horner, poly_horner_fma, sign_change, sign_change_or_zero, sum_lanes4,
    sum_naive, sum_neumaier, sum_neumaier_lanes4,
};
