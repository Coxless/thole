# AGENTS.md

Guidance for AI agents working in the `thole` repository.

## Project Summary

`thole` is a pure Rust scientific computing workspace (no C/Fortran, no `-sys` crates, no external numerical engines) paired with Lean 4 proofs, a separate-process verification oracle (`thole-oracle`), and Python bindings (`bindings/python`).

Read these first when making design decisions:

- [CONCEPT.md](CONCEPT.md) — founding principles, layout, conventions, open questions
- [VERIFICATION.md](VERIFICATION.md) — core verification strategy (tool selection matrix, guarantee boundaries, optimization-friendly contracts)
- [PLAN_A.ja.md](PLAN_A.ja.md) — active implementation plan (orbital mechanics / ephemeris → verified AI surrogate)

## Non-Negotiable Principles

- **Pure Rust computational crates**: everything under `crates/` must stay pure Rust (`scripts/check-pure-rust.sh`). Never link Lean, C, or Fortran into computational crates. Any C/Fortran reference implementations and differential test harnesses belong under `reference/`.
- **Keep Lean out of runtime dependencies**: `thole-oracle` is a separate executable built by `lake build thole-oracle` and invoked over `stdin`/`stdout` with 16-hex-digit `f64` bit patterns.
- **No `sorry` in Lean**: CI and `scripts/check.sh lean` reject any `sorry` under `crates/` or `oracle/`.
- **English only for code and canonical docs**: follow [CONCEPT.md](CONCEPT.md) §3.6 (existing `*.ja.md` files are Japanese planning/README mirrors).
- **Respect crate boundaries**: `thole` itself focuses on general numerical crates (`thole-core`, `thole-roots`, `thole-quad`, `thole-linalg`, `thole-ode`). Domain-specific astronomy / AI surrogate code belongs in a separate repository/workspace unless explicitly staged here for a PoC.

## Verification Strategy (Summary)

Follow [VERIFICATION.md](VERIFICATION.md):

- Separate the **Lean specification** (`crates/<crate>/lean/<Algorithm>/Defs.lean` + proofs in `<Algorithm>.lean`) from the **optimizable Rust implementation**.
- Prefer **`bound` / invariant contracts** (convergence, residuals, roundoff bounds, conservation laws) so Rust optimization (FMA, SIMD, algorithm improvements) remains possible. Use bit-exact `spec` checks selectively where appropriate.
- Choose the right tool per target:
  - Discrete/integer pure functions (e.g., `cal2jd`, `jd2cal`): consider `cargo hax into lean` (`Charon` + `Aeneas`).
  - `f64` numerical algorithms: Lean 4 definitions/proofs + `thole-oracle` (and `FloatLib` for IEEE 754 `f64` models, `interval`, and `roundoff` bounds).
  - Optimized implementations / AI surrogates: verify against the same mathematical/physical invariants.
  - Edge cases (`NaN`, `Inf`, overflow): hard-input tests (and `Kani` where helpful).
- Always state clearly what is **Proved / Tested / Assumed / Out of scope**, and include **negative oracle tests** that require `fail`.

## Completion Criteria (5-Point Set)

For every new algorithm/feature, deliver all five:

1. Rust implementation + reference-value tests
2. Documentation (referencing Lean theorems under `# Proofs`)
3. Python bindings (`bindings/python`) + tests (`crates/<crate>/python/`)
4. Lean 4 definitions & proofs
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
