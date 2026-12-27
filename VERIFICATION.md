# Verification Strategy

The core methodology of `thole`: **pure Rust numerical computing paired with Lean 4 proofs and reproducible verification, without giving up the freedom to optimize Rust code.**

See [CONCEPT.md](CONCEPT.md) §3.5 for the baseline design. This document records the refined strategy adopted for ongoing work and public sharing.

## Core Principles

1. **One specification, separated from optimization.**
   - Lean 4 holds the readable specification and proofs over the mathematical domain (e.g., `ℝ`).
   - Rust holds the runnable, optimizable pure Rust implementation (`std` only, no C/Fortran, no Lean linked in).
   - Keep correctness and speed decoupled: optimizing Rust (FMA, SIMD, better algorithms) must not break the verification contract.

2. **Use `bound` / invariant contracts as the primary gate; use bit-exact `spec` selectively.**
   - Bit-exact agreement (`spec` over an `f64` model) catches subtle divergence but conflicts with FMA, SIMD, and operation reordering.
   - Error-bound and invariant checks (`bound`: convergence, residuals, roundoff limits, conservation laws) survive optimization and transfer directly to fast variants and AI surrogates.

3. **Be explicit about guarantees.**
   Every algorithm/module documents four buckets:
   - **Proved**: checked by `lake build` (no `sorry`).
   - **Tested**: checked by `thole-oracle`, `proptest`, and reference tests (not a proof).
   - **Assumed**: bounds taken from the literature (until proved, e.g., with `FloatLib`).
   - **Out of scope**: `NaN`, infinities, overflow, and non-polynomial functions outside the oracle (covered by crate tests and reference tests).

4. **Prove the oracle can fail.**
   Every oracle check includes negative tests that feed a deliberately wrong result and require `fail`.

## Tool Selection Matrix

Do not force one tool onto every problem. Pick the simplest tool that matches the code:

| Target | Approach | Guarantee |
|---|---|---|
| **Discrete / integer pure functions** (e.g., `cal2jd`, `jd2cal`) | Rust → Lean extraction (`cargo hax into lean` / `Charon` + `Aeneas`, optionally managed with `Keal`) | Implementation-level functional correctness & no-panic proofs |
| **`f64` numerical algorithms** (e.g., `bisect`, `brent`, `newton`, ODE) | Hand-written Lean 4 spec & proofs (`Defs.lean` + `*.lean`) + separate-process `thole-oracle` (`bound` first, `spec` where exact/stable) + `FloatLib` (for IEEE 754 `f64` models, `interval`, `roundoff` bounds) | Mathematical properties proved; roundoff/error bounds progressively moved from assumed → proved; Rust agreement tested |
| **Optimized implementations & AI surrogates** (SIMD, FMA, neural surrogates) | Freely optimized Rust / models checked against the same invariants, residual bounds, and conservation laws (plus reference implementations) | Verified against physical/mathematical contracts |
| **Edge cases** (`NaN`, `Inf`, overflow, no-panic) | Unit/hard-input tests and, where useful, `Kani` bounded model checking | Edge-case safety |

## Standard 5-Point Workflow

An area is complete when all five exist ([CONCEPT.md](CONCEPT.md) §3.3):

1. Rust implementation and reference-value tests
2. Documentation (including `# Proofs` and guarantee boundaries)
3. Python bindings (`bindings/python`) and pytest tests
4. Lean 4 definitions and mathematical proofs (document any unproved items and why)
5. `thole-oracle` checks (including negative tests that require `fail`)

## Publishable Recipe

When sharing an algorithm or phase publicly (e.g., `newton` + Kepler's equation), include:

- The **Proved / Tested / Assumed / Out of scope** table
- The **contract that survives optimization** (`bound` / invariant checks)
- **Negative oracle tests** proving the verifier rejects bad outputs
- **Reproducible checks & benchmarks** (`scripts/check.sh`, plus optimization notes and known failures)

## Single Entrypoint for Checks

Run checks via [scripts/check.sh](scripts/check.sh):

- `scripts/check.sh rust`
- `scripts/check.sh python`
- `scripts/check.sh lean`
- `scripts/check.sh oracle`
- `scripts/check.sh all`
