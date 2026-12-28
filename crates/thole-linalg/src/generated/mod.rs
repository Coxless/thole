//! IR-generated 3D vector and rotation matrix kernels (`ir/TholeIR/Modules.lean`).
//!
//! Regenerate with `cd ir && lake exe thole-ir`.

#[rustfmt::skip]
#[allow(unused_parens)]
mod kernels;

pub use kernels::{
    cross3, dot3, mat3_det, mat3_mul_mat3, mat3_mul_vec3, mat3_transpose, norm3, normalize3, rot_x,
    rot_y, rot_z,
};
