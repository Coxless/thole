# `thole-ir`: Minimal DAG IR Kernel Generator

Zero-dependency Lean 4 project implementing the hybrid minimal-IR → pure Rust
kernel generator described in [PLAN_IR.ja.md](../PLAN_IR.ja.md).

## Why a separate Lake project?

The root `lakefile.toml` depends on `mathlib` (for real-analysis proofs in
`crates/thole-roots/lean/` and the rational oracle in `oracle/lean/`). Keeping
`ir/` dependency-free ensures daily code generation, structural checks, and
modular algebraic proofs finish in ~1 second. Any future `FloatLib`
(Mathlib-dependent) roundoff/interval verification belongs in a separate
directory/project.

## Architecture

Three-level typed DAG IR (`Expr` → `FnDef` → `Module`):

- **Layer 0 (`externCall` / `ExternSig`)**: external primitives (`sin`, `cos`,
  `sqrt`, etc.) and cross-crate helpers.
- **Layer 1 (`coreModule` → `crates/thole-core/src/generated/kernels.rs`)**:
  foundational numerical kernels (`poly_horner`, `poly_horner_fma`,
  `chebyshev_eval`, `sum_naive`, `sum_lanes4`, `sum_neumaier`,
  `sum_neumaier_lanes4`, `sign_change`, `sign_change_or_zero`).
- **Layer 2 (`linalgModule` → `crates/thole-linalg/src/generated/kernels.rs`)**:
  3D vector and rotation matrix kernels (`dot3`, `cross3`, `norm3`,
  `normalize3`, `rot_x`, `rot_y`, `rot_z`, `mat3_transpose`, `mat3_det`,
  `mat3_mul_vec3`, `mat3_mul_mat3`). Functions reuse lower-layer functions via
  `call` (normal Rust function calls, never duplicated or AST-inlined) and
  `let` bindings for intermediates (`let s = angle.sin(); let c = angle.cos();`).
- **Layer 3 (hand-written pure Rust)**: control flow, iterative solvers
  (`bisect`, `brent`, `newton`), calendar integer logic, I/O, Python bindings.

## Guarantee Boundaries

| Category | Scope |
|---|---|
| **Proved** | Modular `fnEnv` semantics and algebraic theorems in `TholeIR/Proofs.lean` with zero `sorry`: `norm3_sq_eq_dot3` (reusing `dot3_spec` without unfolding `dot3`), `poly_horner_spec`, `poly_horner_fma_spec`, `chebyshev_eval_spec`, `sum_naive_spec`, `sum_lanes4_spec`, `dot3_symm`, `cross3_orth_a`/`b`, `mat3_mul_vec3_spec`, `rot_x`/`y`/`z` orthogonality ($R^\top R = I$) and $\det(R) = +1$ (assuming $c^2 + s^2 = 1$), plus negative bug theorems. |
| **Tested** | Generated pure Rust kernels tested in `crates/thole-core/tests/kernels.rs`, `crates/thole-linalg/tests/kernels.rs`, and `thole-oracle` (including negative tests). Codegen reproducibility is checked via `lake exe thole-ir --check`. |
| **Assumed** | `TholeIR/CodegenRust.lean` (TCB), `rustc`/LLVM, CPU instructions, `extern` `libm` functions (`sin`/`cos`/`sqrt` and $\sin^2\theta + \cos^2\theta = 1$), and unproved floating-point roundoff bounds. |
| **Out of scope** | `NaN`/`Inf`/overflow semantics (partially covered by unit tests), recursion, higher-order closures, dynamic dispatch, I/O, GPU/SIMD intrinsics. |

## Usage

```sh
cd ir
lake build
lake exe thole-ir            # writes crates/thole-core/src/generated/kernels.rs and crates/thole-linalg/src/generated/kernels.rs
lake exe thole-ir --check    # fails if committed generated files differ from current codegen output
```
