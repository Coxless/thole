# Reference Implementations (`reference/`)

This directory isolates **non-Rust reference implementations** (C, Fortran, etc.),
differential test harnesses, and benchmark drivers used to verify pure Rust
crates under `crates/`.

## Rules

- **Never depend on `reference/` from `crates/`.** Computational crates must
  stay pure Rust (`scripts/check-pure-rust.sh`).
- Keep each library in its own subdirectory: `reference/<lib>/`.
- Record the upstream version or commit in `reference/<lib>/VERSION` (or a
  local `README.md`) so differential checks remain reproducible.
- Provide an executable `reference/<lib>/check.sh` entrypoint. `scripts/check.sh ref`
  runs every `reference/*/check.sh` (or `scripts/check.sh ref <lib>` for one).
- CI runs `reference/` in its own job only when files under `reference/**` (or
  shared CI scripts) change, keeping C/Fortran toolchains out of the Rust,
  Python, Lean, and oracle jobs.
