//! Reference-value and edge-case tests for IR-generated `thole-core` kernels.

use thole_core::{
    chebyshev_eval, poly_horner, poly_horner_fma, sign_change, sign_change_or_zero, sum_lanes4,
    sum_naive, sum_neumaier, sum_neumaier_lanes4,
};

#[test]
fn poly_horner_matches_exact_values() {
    // p(x) = -2 + 0*x + 1*x^2
    let c = [-2.0, 0.0, 1.0];
    assert_eq!(poly_horner(&c, 3.0), 7.0);
    assert_eq!(poly_horner_fma(&c, 3.0), 7.0);
    assert_eq!(poly_horner(&[], 5.0), 0.0);
    assert_eq!(poly_horner_fma(&[], 5.0), 0.0);
    assert_eq!(poly_horner(&[4.0], 9.0), 4.0);
}

#[test]
fn chebyshev_eval_matches_basis_polynomials() {
    // T_0(x) = 1, T_1(x) = x, T_2(x) = 2x^2 - 1, T_3(x) = 4x^3 - 3x
    let x = 0.7;
    assert_eq!(chebyshev_eval(&[], x), 0.0);
    assert_eq!(chebyshev_eval(&[3.5], x), 3.5);
    assert!((chebyshev_eval(&[0.0, 1.0], x) - x).abs() < 1e-15);
    assert!((chebyshev_eval(&[0.0, 0.0, 1.0], x) - (2.0 * x * x - 1.0)).abs() < 1e-15);
    assert!((chebyshev_eval(&[0.0, 0.0, 0.0, 1.0], x) - (4.0 * x * x * x - 3.0 * x)).abs() < 1e-15);
    // Linear combination: 1*T_0 + 2*T_1 - 0.5*T_2
    let expected = 1.0 + 2.0 * x - 0.5 * (2.0 * x * x - 1.0);
    assert!((chebyshev_eval(&[1.0, 2.0, -0.5], x) - expected).abs() < 1e-15);
}

#[test]
fn sums_agree_on_regular_and_empty_inputs() {
    let xs: Vec<f64> = (1..=103).map(|i| i as f64).collect();
    let expected = 103.0 * 104.0 / 2.0;
    assert_eq!(sum_naive(&[]), 0.0);
    assert_eq!(sum_lanes4(&[]), 0.0);
    assert_eq!(sum_neumaier(&[]), 0.0);
    assert_eq!(sum_neumaier_lanes4(&[]), 0.0);
    assert_eq!(sum_naive(&xs), expected);
    assert_eq!(sum_lanes4(&xs), expected);
    assert_eq!(sum_neumaier(&xs), expected);
    assert_eq!(sum_neumaier_lanes4(&xs), expected);
}

#[test]
fn neumaier_recovers_catastrophic_cancellation() {
    let xs = [1.0, 1e100, 1.0, -1e100];
    assert_eq!(sum_naive(&xs), 0.0);
    assert_eq!(sum_neumaier(&xs), 2.0);
    assert_eq!(sum_neumaier_lanes4(&xs), 2.0);
}

#[test]
fn sign_change_predicates_avoid_underflow_and_handle_zeros() {
    assert!(sign_change(-1.0, 1.0));
    assert!(sign_change(1.0, -1.0));
    assert!(!sign_change(1.0, 1.0));
    assert!(!sign_change(-1.0, -1.0));
    assert!(!sign_change(0.0, 1.0));
    assert!(!sign_change(-0.0, 1.0));
    assert!(!sign_change(f64::NAN, 1.0));
    assert!(!sign_change(1e-200, 1e-200));

    assert!(sign_change_or_zero(0.0, 1.0));
    assert!(sign_change_or_zero(-0.0, 1.0));
    assert!(sign_change_or_zero(-1.0, 1.0));
    assert!(!sign_change_or_zero(1e-200, 1e-200));
}

#[test]
fn generated_code_has_no_unsafe_or_duplicate_poly_horner() {
    let src = include_str!("../src/generated/kernels.rs");
    assert_eq!(src.matches("pub fn poly_horner(").count(), 1);
    assert_eq!(src.matches("pub fn sum_neumaier(").count(), 1);
    assert!(
        !src.lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .any(|l| l.contains("unsafe"))
    );
}
