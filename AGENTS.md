# AGENTS.md

Guidance for AI agents working in the `thole` repository.

## Project Summary

`thole` is a pure Rust scientific computing workspace (no C/Fortran, no `-sys` crates, no external numerical engines) paired with Lean 4 proofs, a separate-process verification oracle (`thole-oracle`), and Python bindings (`bindings/python`).

Read these first when making design decisions:

- [CONCEPT.md](CONCEPT.md) — founding principles, layout, conventions, open questions
- [VERIFICATION.md](VERIFICATION.md) — core verification strategy (tool selection matrix, guarantee boundaries, optimization-friendly contracts)
- [PLAN_A.ja.md](PLAN_A.ja.md) — active implementation plan (orbital mechanics / ephemeris → verified AI surrogate)
- [PLAN_IR.ja.md](PLAN_IR.ja.md) — active plan for hybrid minimal-IR → pure Rust kernel generation (DAG modules for numerical/astronomy hot paths)

## Non-Negotiable Principles

- **Pure Rust computational crates**: everything under `crates/` must stay pure Rust (`scripts/check-pure-rust.sh`). Never link Lean, C, or Fortran into computational crates. Generated Rust kernels must also be dependency-free, `unsafe`-free, and warning-free pure Rust. Any C/Fortran reference implementations and differential test harnesses belong under `reference/`.
- **Keep Lean out of runtime and default builds**: `thole-oracle` is a separate executable built by `lake build thole-oracle` and invoked over `stdin`/`stdout` with 16-hex-digit `f64` bit patterns. Commit generated `crates/<crate>/src/generated/*.rs` files so root `cargo build` / `cargo test` always work without Lean.
- **No `sorry` in Lean**: CI and `scripts/check.sh lean` reject any `sorry` under `crates/`, `oracle/`, or the Lean IR generator directory (once added).
- **English only for code and canonical docs**: follow [CONCEPT.md](CONCEPT.md) §3.6 (existing `*.ja.md` files are Japanese planning/README mirrors).
- **Respect crate boundaries**: `thole` itself focuses on general numerical crates (`thole-core`, `thole-roots`, `thole-quad`, `thole-linalg`, `thole-ode`). Domain-specific astronomy / AI surrogate code belongs in a separate repository/workspace unless explicitly staged here for a PoC.

## Hybrid Minimal-IR Kernel Generation

Follow [PLAN_IR.ja.md](PLAN_IR.ja.md) when adding or migrating numerical hot paths:

- **Hybrid split**:
  - **IR-generated (inner hot paths)**: pure numerical kernels only (polynomial / Chebyshev evaluation, Neumaier / laned sums, `sign_change`, 3D vector ops, rotation matrices, `mat3` products, coordinate transform cores).
  - **Hand-written pure Rust (outer control flow & API)**: iterative solvers (`bisect`, `brent`, `newton`), discrete/integer calendar logic (`cal2jd` / `jd2cal`), file I/O, error types, and Python bindings.
- **DAG module architecture (`Expr` → `FnDef` → `Module`)**:
  - Layer 0: external primitives (`sin`, `cos`, `sqrt`, `atan2`, etc. — TCB / **Assumed**).
  - Layer 1: foundational numerical kernels (`thole-core`: e.g., `poly_horner`, `chebyshev_eval`, `sum_neumaier`, `sign_change`).
  - Layer 2: pure 3D/astronomy compute blocks (`thole-linalg` and downstream: e.g., `dot3`, `cross3`, `norm3`, `rot_x/y/z`, `mat3_mul_vec3`, `mat3_mul_mat3`, precession/ephemeris cores).
  - Layer 3: hand-written pure Rust control flow / APIs calling generated functions normally.
- **Reuse without duplication**:
  - Model modules as acyclic (DAG), topologically ordered `Module`s. Never duplicate or inline-expand a callee's AST into every caller; emit each function once and call it via `call` (normal Rust function call).
  - Align Lean `Module` boundaries with Rust crate boundaries (`thole-core` → `thole-linalg` → astronomy repo). Use `call` within the same crate/module; declare cross-crate helpers and `libm` primitives via `ExternSig` / `externCall` and reuse their spec theorems via Lean `import`.
  - Use `let` bindings for common subexpressions and intermediates (e.g., `let s = x.sin(); let c = x.cos();`).
- **Keep the IR minimal (avoid compiler bloat)**:
  - Out of scope for the IR: recursion, mutual recursion, higher-order closures, dynamic dispatch, control-flow solvers, I/O, and GPU/SIMD intrinsics. Check if a need fits `call` / `let` before adding a new IR constructor.
  - Keep `FloatLib` (Mathlib-dependent) verification separated from the fast, zero-dependency core IR generator project so daily codegen and proofs stay fast.
  - Treat `CodegenRust` as TCB (**Assumed**) for now; guard it with explicit parenthesization, `f64::from_bits(0x...)` literals, differential tests, negative tests, and `Kani` where helpful.

## Verification Strategy (Summary)

Follow [VERIFICATION.md](VERIFICATION.md) and [PLAN_IR.ja.md](PLAN_IR.ja.md):

- Separate the **Lean specification** (`crates/<crate>/lean/<Algorithm>/Defs.lean` + proofs in `<Algorithm>.lean`) from the **optimizable Rust implementation** (or generated `crates/<crate>/src/generated/` kernel).
- For DAG IR modules, write **modular proofs** over `fnEnv`: when proving kernel A that calls B, reuse B's specification theorem instead of unfolding B's body.
- Prefer **`bound` / invariant contracts** (convergence, residuals, roundoff bounds, conservation laws, orthogonality/determinant invariants) so Rust optimization (FMA, SIMD, algorithm improvements) remains possible. Use bit-exact `spec` checks selectively where appropriate.
- Choose the right tool per target:
  - Pure numerical hot-path kernels: minimal DAG IR → pure Rust generation + modular Lean proofs (`FloatLib` in a separate project for `roundoff` / `interval` bounds).
  - Discrete/integer pure functions (e.g., `cal2jd`, `jd2cal`): consider `cargo hax into lean` (`Charon` + `Aeneas`).
  - Hand-written `f64` numerical algorithms: Lean 4 definitions/proofs + `thole-oracle` (and `FloatLib` where helpful).
  - Optimized implementations / AI surrogates: verify against the same mathematical/physical invariants.
  - Edge cases (`NaN`, `Inf`, overflow): hard-input tests (and `Kani` where helpful).
- Always state clearly what is **Proved / Tested / Assumed / Out of scope** (including `CodegenRust`, `rustc`/LLVM, CPU instructions, and `extern` `libm` functions such as `sin`/`cos`/`sqrt` under **Assumed**), and include **negative oracle tests** that require `fail`.

## Completion Criteria (5-Point Set)

For every new algorithm/feature, deliver all five:

1. Rust implementation (hand-written or committed IR-generated pure Rust with zero duplicates/`unsafe`/warnings) + reference-value tests
2. Documentation (referencing Lean theorems under `# Proofs`, with **Proved / Tested / Assumed / Out of scope**)
3. Python bindings (`bindings/python`) + tests (`crates/<crate>/python/`)
4. Lean 4 definitions & proofs (modular proofs for IR kernels, zero `sorry`)
5. `thole-oracle` checks (including negative tests)

## Commands

Use [scripts/check.sh](scripts/check.sh) (shared by CI and `workshop run -- check`):

- `scripts/check.sh rust`
- `scripts/check.sh python`
- `scripts/check.sh lean`
- `scripts/check.sh oracle`
- `scripts/check.sh package`
- `scripts/check.sh ref` (optional `[lib]`)
- `scripts/check.sh all`

Note: `thole-py` and `thole-oracle` are workspace members outside `default-members`, so root `cargo build` / `cargo test` work without Python or Lean.
