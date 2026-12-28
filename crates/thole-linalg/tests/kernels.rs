//! Reference-value, invariant, and DAG reuse tests for IR-generated `thole-linalg` kernels.

use std::f64::consts::{FRAC_PI_2, PI};
use thole_linalg::{
    cross3, dot3, mat3_det, mat3_mul_mat3, mat3_mul_vec3, mat3_transpose, norm3, normalize3, rot_x,
    rot_y, rot_z,
};

fn assert_mat3_close(a: [[f64; 3]; 3], b: [[f64; 3]; 3], eps: f64) {
    for i in 0..3 {
        for j in 0..3 {
            assert!(
                (a[i][j] - b[i][j]).abs() <= eps,
                "mismatch at ({i}, {j}): {} vs {}",
                a[i][j],
                b[i][j]
            );
        }
    }
}

fn assert_vec3_close(a: [f64; 3], b: [f64; 3], eps: f64) {
    for i in 0..3 {
        assert!(
            (a[i] - b[i]).abs() <= eps,
            "mismatch at {i}: {} vs {}",
            a[i],
            b[i]
        );
    }
}

const I3: [[f64; 3]; 3] = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];

#[test]
fn vector_ops_match_identities() {
    let a = [1.0, 2.0, 3.0];
    let b = [4.0, -5.0, 6.0];
    assert_eq!(dot3(a, b), 12.0);
    assert_eq!(dot3(a, b), dot3(b, a));
    assert_eq!(norm3([3.0, 4.0, 0.0]), 5.0);

    let c = cross3(a, b);
    assert_eq!(c, [27.0, 6.0, -13.0]);
    assert_eq!(dot3(a, c), 0.0);
    assert_eq!(dot3(b, c), 0.0);

    assert_eq!(normalize3([0.0, 0.0, 0.0]), [0.0, 0.0, 0.0]);
    let u = normalize3([3.0, 4.0, 0.0]);
    assert_vec3_close(u, [0.6, 0.8, 0.0], 1e-15);
    assert!((norm3(u) - 1.0).abs() < 1e-15);
}

#[test]
fn rotation_matrices_are_orthogonal_with_det_one() {
    for angle in [-2.3, -FRAC_PI_2, -0.5, 0.0, 0.37, 1.23, FRAC_PI_2, PI] {
        for r in [rot_x(angle), rot_y(angle), rot_z(angle)] {
            let rt_r = mat3_mul_mat3(mat3_transpose(r), r);
            assert_mat3_close(rt_r, I3, 1e-14);
            assert!(
                (mat3_det(r) - 1.0).abs() < 1e-14,
                "det mismatch for angle {angle}: {}",
                mat3_det(r)
            );
        }
    }
}

#[test]
fn rotation_quarter_turns_match_expected_axes() {
    assert_vec3_close(
        mat3_mul_vec3(rot_x(FRAC_PI_2), [0.0, 1.0, 0.0]),
        [0.0, 0.0, 1.0],
        1e-15,
    );
    assert_vec3_close(
        mat3_mul_vec3(rot_y(FRAC_PI_2), [0.0, 0.0, 1.0]),
        [1.0, 0.0, 0.0],
        1e-15,
    );
    assert_vec3_close(
        mat3_mul_vec3(rot_z(FRAC_PI_2), [1.0, 0.0, 0.0]),
        [0.0, 1.0, 0.0],
        1e-15,
    );
}

#[test]
fn generated_code_has_no_duplicate_dot3_or_unsafe() {
    let src = include_str!("../src/generated/kernels.rs");
    assert_eq!(src.matches("pub fn dot3(").count(), 1);
    assert!(src.contains("f64::sqrt(dot3(a, a))"));
    assert!(src.contains("let bt = mat3_transpose(b);"));
    assert!(
        !src.lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .any(|l| l.contains("unsafe"))
    );
}
