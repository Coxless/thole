/-
# TholeIR.Modules

Top-level generated Rust modules mapped 1:1 to Rust crate boundaries:
- `thole-core`   → `crates/thole-core/src/generated/kernels.rs`
- `thole-linalg` → `crates/thole-linalg/src/generated/kernels.rs`
-/
import TholeIR.CodegenRust

namespace TholeIR

/-- Layer 1 slice kernels emitted into `thole-core`. -/
def coreSliceKernels : List SliceKernel :=
  [ polyHornerSliceKernel false
  , polyHornerSliceKernel true
  , chebyshevEvalKernel
  , sumNaiveKernel
  , sumLanes4Kernel
  , sumNeumaierKernel
  , sumNeumaierLanes4Kernel ]

/-- Layer 1 DAG module for `thole-core`. -/
def coreModule : Module :=
  { externs := []
    fns := coreFns }

/-- Emit `crates/thole-core/src/generated/kernels.rs`. -/
def generateCoreRust : String :=
  emitModuleRust "thole-core" coreModule coreSliceKernels

/-- Emit `crates/thole-linalg/src/generated/kernels.rs`. -/
def generateLinalgRust : String :=
  emitModuleRust "thole-linalg" linalgModule

end TholeIR
