/-
CLI entry point for `thole-ir`.

Usage (from `ir/`):
- `lake exe thole-ir`         — writes generated kernels into `../crates/*/src/generated/kernels.rs`
- `lake exe thole-ir --check` — verifies committed generated files match codegen output exactly
-/
import TholeIR.Proofs
import TholeIR.Modules

open TholeIR

private def targets : List (String × String) :=
  [ ("../crates/thole-core/src/generated/kernels.rs", generateCoreRust)
  , ("../crates/thole-linalg/src/generated/kernels.rs", generateLinalgRust) ]

private def ensureParentDir (path : System.FilePath) : IO Unit := do
  match path.parent with
  | some dir => IO.FS.createDirAll dir
  | none     => pure ()

def main (args : List String) : IO UInt32 := do
  let checkOnly := args.contains "--check"
  let mut ok := true
  for (pathStr, expected) in targets do
    let path : System.FilePath := pathStr
    if checkOnly then
      if !(← path.pathExists) then
        IO.eprintln s!"missing generated file: {pathStr}"
        ok := false
      else
        let actual ← IO.FS.readFile path
        if actual != expected then
          IO.eprintln s!"out-of-date generated file: {pathStr} (run `cd ir && lake exe thole-ir`)"
          ok := false
        else
          IO.println s!"up to date: {pathStr} ({expected.length} bytes)"
    else
      ensureParentDir path
      IO.FS.writeFile path expected
      IO.println s!"generated: {pathStr} ({expected.length} bytes)"
  if ok then pure 0 else pure 1
