//! Dense linear algebra and IR-generated 3D vector / rotation matrix kernels.
//!
//! # Proofs
//!
//! The 3D kernels re-exported from `generated` are emitted from the minimal
//! zero-dependency Lean 4 DAG module in `ir/` (`TholeIR/IR.lean`,
//! `TholeIR/Modules.lean`). Each function is emitted once and reused via normal
//! Rust calls (e.g. `norm3` calls `dot3`; `mat3_mul_mat3` calls
//! `mat3_transpose` and `dot3`).
//!
//! See `ir/TholeIR/Proofs.lean` for zero-`sorry` modular proofs:
//! `dot3_eval_eq_spec`, `dot3_symm`, `norm3_eval_eq_modular`, `cross3_orth_a`,
//! `cross3_orth_b`, `mat3_mul_vec3_eval_eq_modular`,
//! `mat3_mul_mat3_eval_eq_modular`, `rot_x_orth`/`rot_y_orth`/`rot_z_orth`,
//! and `rot_x_det`/`rot_y_det`/`rot_z_det`.
//!
//! - **Proved**: modular `fnEnv` semantics and exact algebraic invariants
//!   ($R^\top R = I$, $\det R = +1$, assuming $c^2 + s^2 = 1$).
//! - **Tested**: orthogonality, determinant, vector identities, and
//!   zero-duplication codegen checks in `tests/kernels.rs`.
//! - **Assumed**: `TholeIR/CodegenRust.lean` (TCB), `rustc`/LLVM, CPU
//!   instructions, and `extern` `libm` functions (`f64::sqrt`, `f64::sin`,
//!   `f64::cos`, including $\sin^2\theta + \cos^2\theta = 1$).
//! - **Out of scope**: `NaN`/`Inf`/overflow semantics beyond unit tests and
//!   GPU/SIMD intrinsics.

mod generated;

pub use generated::{
    cross3, dot3, mat3_det, mat3_mul_mat3, mat3_mul_vec3, mat3_transpose, norm3, normalize3, rot_x,
    rot_y, rot_z,
};
