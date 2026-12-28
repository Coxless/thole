#!/usr/bin/env bash
# The checks of the project, shared by CI (.github/workflows/ci.yml) and the
# workshop actions (.workshop/dev.yaml). Change them here, nowhere else.
#
# Usage: scripts/check.sh <rust|python|lean|ir|oracle|package|ref|all>...
#        scripts/check.sh ref [lib]
set -euo pipefail
cd "$(dirname "$0")/.."

check_rust() {
    cargo fmt --all --check
    cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
    cargo test --all-features --locked
    cargo test --no-default-features --locked
    RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features --locked
    scripts/check-pure-rust.sh
}

# Rebuilds the bindings, then runs the Python tests of every area.
check_python() {
    cd bindings/python
    uv sync --locked --reinstall-package thole
    uv run pytest
}

check_lean() {
    lake build
    if grep -rnw --include='*.lean' sorry crates oracle ir; then
        echo "error: sorry found in the Lean proofs" >&2
        return 1
    fi
}

# Builds the zero-dependency Lean DAG IR generator, rejects any `sorry`, and
# verifies that committed `crates/*/src/generated/*.rs` match codegen output.
check_ir() {
    (
        cd ir
        lake build
        if grep -rnw --include='*.lean' sorry TholeIR Main.lean; then
            echo "error: sorry found in the Lean IR generator" >&2
            return 1
        fi
        lake exe thole-ir --check
    )
}

# Checks the results of the Rust code against the Lean definitions. Needs both
# toolchains: Lean builds the oracle executable, and the Rust tests run it.
check_oracle() {
    lake build thole-oracle
    cargo test -p thole-oracle --locked
}

# Verifies that the crates can be packaged for crates.io. Nothing is uploaded.
check_package() {
    cargo publish --workspace --dry-run --locked
}

# Runs reference/ C/Fortran differential test harnesses when present.
# Usage: check_ref [lib]
check_ref() {
    local target="${1-}"
    local found=false
    if [[ -n "$target" ]]; then
        local script="reference/${target}/check.sh"
        if [[ ! -x "$script" ]]; then
            echo "error: executable not found: $script" >&2
            return 1
        fi
        "$script"
        return 0
    fi
    if [[ -d reference ]]; then
        for script in reference/*/check.sh; do
            [[ -f "$script" ]] || continue
            found=true
            "$script"
        done
    fi
    if ! $found; then
        echo "no reference/*/check.sh scripts found; skipping"
    fi
}

if [[ $# -eq 0 ]]; then
    echo "usage: $0 <rust|python|lean|ir|oracle|package|ref|all>..." >&2
    exit 2
fi
if [[ "$1" == "ref" && $# -eq 2 ]]; then
    (check_ref "$2")
    exit 0
fi
for target in "$@"; do
    case "$target" in
        rust | python | lean | ir | oracle | package | ref) (check_"$target") ;;
        all) for t in rust python lean ir oracle package ref; do (check_"$t"); done ;;
        *)
            echo "unknown check: $target" >&2
            exit 2
            ;;
    esac
done
