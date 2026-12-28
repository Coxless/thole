/-!
# TholeIR.IR

Minimal typed DAG intermediate representation (`Expr` → `FnDef` → `Module`) for
pure Rust numerical kernels (see `PLAN_IR.ja.md`).

Design goals:
- **Zero recursion**: functions in a `Module` are topologically ordered and form
  a DAG.
- **Reuse without duplication**: callers invoke sibling functions via `call`
  (emitted as normal Rust calls) rather than inlining the callee AST.
- **Clean boundaries**: `libm` primitives (`sin`, `cos`, `sqrt`) and cross-crate
  helpers are declared via `ExternSig` and invoked via `externCall`.
- **Minimal surface**: no closures, dynamic dispatch, control-flow solvers, or
  I/O. Local intermediates use `letE`.
-/

namespace TholeIR

/-- Minimal value types supported by the IR. -/
inductive Ty where
  | f64
  | bool
  | vec3
  | mat3
  deriving Repr, DecidableEq, Inhabited

/-- External (hand-written Rust / `libm` / cross-crate) function signature. -/
structure ExternSig where
  name     : String
  rustPath : String
  params   : List Ty
  ret      : Ty
  deriving Repr, DecidableEq, Inhabited

/-- Typed expression IR for pure numerical kernels. -/
inductive Expr : Ty → Type where
  | var        (name : String) (t : Ty) : Expr t
  | litF64     (bits : UInt64) : Expr .f64
  | litBool    (b : Bool) : Expr .bool
  -- Scalar arithmetic
  | addF64     (a b : Expr .f64) : Expr .f64
  | subF64     (a b : Expr .f64) : Expr .f64
  | mulF64     (a b : Expr .f64) : Expr .f64
  | divF64     (a b : Expr .f64) : Expr .f64
  | negF64     (a : Expr .f64) : Expr .f64
  | fmaF64     (a b c : Expr .f64) : Expr .f64
  | absF64     (a : Expr .f64) : Expr .f64
  -- Comparisons and boolean operations
  | eqF64      (a b : Expr .f64) : Expr .bool
  | ltF64      (a b : Expr .f64) : Expr .bool
  | gtF64      (a b : Expr .f64) : Expr .bool
  | andBool    (a b : Expr .bool) : Expr .bool
  | orBool     (a b : Expr .bool) : Expr .bool
  | notBool    (a : Expr .bool) : Expr .bool
  | neBool     (a b : Expr .bool) : Expr .bool
  -- Structured bindings & conditional
  | letE       {t1 t2 : Ty} (name : String) (val : Expr t1) (body : Expr t2) : Expr t2
  | ifE        {t : Ty} (cond : Expr .bool) (thn els : Expr t) : Expr t
  -- 3D vector `[f64; 3]` and row-major 3x3 matrix `[[f64; 3]; 3]`
  | vec3Mk     (x y z : Expr .f64) : Expr .vec3
  | vec3Get    (v : Expr .vec3) (i : Fin 3) : Expr .f64
  | mat3Mk     (r0 r1 r2 : Expr .vec3) : Expr .mat3
  | mat3Row    (m : Expr .mat3) (i : Fin 3) : Expr .vec3
  -- DAG calls (never AST-inlined)
  | call       (fnName : String) (ret : Ty) (args : List (Sigma Expr)) : Expr ret
  | externCall (fnName : String) (ret : Ty) (args : List (Sigma Expr)) : Expr ret

/-- Helper to construct a typed argument for `call` / `externCall`. -/
def arg {t : Ty} (e : Expr t) : Sigma Expr := ⟨t, e⟩

/-- A single generated kernel function definition. -/
structure FnDef where
  name   : String
  doc    : String
  params : List (String × Ty)
  ret    : Ty
  body   : Expr ret

/-- Acyclic (DAG), topologically ordered module matching a Rust crate boundary. -/
structure Module where
  externs : List ExternSig
  fns     : List FnDef

/-- Direction for iterating over a slice in a reduction loop. -/
inductive IterDir where
  | rev
  | fwd
  deriving Repr, DecidableEq, Inhabited

/-- Slice reduction kernel descriptor (for `poly_horner`, `sum_*`, etc.). -/
inductive SliceKernel where
  /-- `fold` over `coeffs : &[f64]` with extra parameter `x : f64`. -/
  | polyFold (name doc : String) (dir : IterDir) (accName elemName : String)
             (init step : Expr .f64)
  /-- Clenshaw recurrence for Chebyshev series `coeffs : &[f64]` at `x : f64`. -/
  | chebyshev (name doc : String)
  /-- `fold` over `xs : &[f64]`. -/
  | sumFold (name doc : String) (accName elemName : String)
            (init step : Expr .f64)
  /-- 4-lane accumulator reduction over `xs : &[f64]`. -/
  | sumLanes4 (name doc : String) (init step : Expr .f64)
  /-- Neumaier compensated summation over `xs : &[f64]`. -/
  | sumNeumaier (name doc : String)
  /-- 4-lane Neumaier compensated summation over `xs : &[f64]`. -/
  | sumNeumaierLanes4 (name doc : String)

/-- Convenience IEEE 754 bit pattern constants. -/
def bitsZero : UInt64 := 0x0000000000000000
def bitsOne  : UInt64 := 0x3ff0000000000000
def bitsTwo  : UInt64 := 0x4000000000000000

-- ============================================================================
-- Layer 1: `thole-core` IR definitions
-- ============================================================================

/-- Strict sign change: `(u < 0.0 && v > 0.0) || (u > 0.0 && v < 0.0)`. -/
def signChangeIR : Expr .bool :=
  .orBool
    (.andBool (.ltF64 (.var "u" .f64) (.litF64 bitsZero))
              (.gtF64 (.var "v" .f64) (.litF64 bitsZero)))
    (.andBool (.gtF64 (.var "u" .f64) (.litF64 bitsZero))
              (.ltF64 (.var "v" .f64) (.litF64 bitsZero)))

/-- Bracket sign change (includes zero endpoints, avoids product underflow):
`u == 0.0 || v == 0.0 || ((u < 0.0) != (v < 0.0))`. -/
def signChangeOrZeroIR : Expr .bool :=
  .orBool
    (.orBool (.eqF64 (.var "u" .f64) (.litF64 bitsZero))
             (.eqF64 (.var "v" .f64) (.litF64 bitsZero)))
    (.neBool (.ltF64 (.var "u" .f64) (.litF64 bitsZero))
             (.ltF64 (.var "v" .f64) (.litF64 bitsZero)))

/-- Horner step expression: `acc * x + c` (or `fma(acc, x, c)`). -/
def hornerStepExpr (useFma : Bool) (acc x c : Expr .f64) : Expr .f64 :=
  if useFma then
    .fmaF64 acc x c
  else
    .addF64 (.mulF64 acc x) c

/-- Arbitrary-degree Horner fold over `coeffs : &[f64]` (ascending order). -/
def polyHornerSliceKernel (useFma : Bool := false) : SliceKernel :=
  .polyFold
    (if useFma then "poly_horner_fma" else "poly_horner")
    (if useFma then
      "Evaluates a polynomial (ascending coefficients) via Horner's rule using fused multiply-add."
     else
      "Evaluates a polynomial (ascending coefficients) via Horner's rule.")
    .rev "acc" "c" (.litF64 bitsZero)
    (hornerStepExpr useFma (.var "acc" .f64) (.var "x" .f64) (.var "c" .f64))

/-- Intentionally broken Horner loop (forward instead of reverse) for negative testing. -/
def polyReversedBugKernel : SliceKernel :=
  .polyFold
    "poly_horner_reversed_bug"
    "Intentionally buggy forward-order Horner loop (negative test only)."
    .fwd "acc" "c" (.litF64 bitsZero)
    (hornerStepExpr false (.var "acc" .f64) (.var "x" .f64) (.var "c" .f64))

/-- Clenshaw Chebyshev evaluation over `coeffs : &[f64]`. -/
def chebyshevEvalKernel : SliceKernel :=
  .chebyshev
    "chebyshev_eval"
    "Evaluates a Chebyshev series `sum_k c[k] T_k(x)` using Clenshaw's recurrence."

/-- Naive sequential summation kernel. -/
def sumNaiveKernel : SliceKernel :=
  .sumFold "sum_naive" "Sequential floating-point sum."
    "acc" "x" (.litF64 bitsZero)
    (.addF64 (.var "acc" .f64) (.var "x" .f64))

/-- 4-lane accumulator summation kernel. -/
def sumLanes4Kernel : SliceKernel :=
  .sumLanes4 "sum_lanes4" "Four-lane floating-point sum for instruction-level parallelism."
    (.litF64 bitsZero)
    (.addF64 (.var "acc" .f64) (.var "x" .f64))

/-- Neumaier compensated summation kernel. -/
def sumNeumaierKernel : SliceKernel :=
  .sumNeumaier "sum_neumaier" "Neumaier compensated summation."

/-- 4-lane Neumaier compensated summation kernel. -/
def sumNeumaierLanes4Kernel : SliceKernel :=
  .sumNeumaierLanes4 "sum_neumaier_lanes4" "Four-lane Neumaier compensated summation."

/-- `thole-core` DAG `FnDef`s. -/
def coreFns : List FnDef :=
  [ { name   := "sign_change"
      doc    := "Returns `true` if `u` and `v` have strictly opposite signs (false for `0.0`, `-0.0`, `NaN`)."
      params := [("u", .f64), ("v", .f64)]
      ret    := .bool
      body   := signChangeIR }
  , { name   := "sign_change_or_zero"
      doc    := "Returns `true` if `u` and `v` have opposite signs or either is zero (avoids product underflow)."
      params := [("u", .f64), ("v", .f64)]
      ret    := .bool
      body   := signChangeOrZeroIR } ]

-- ============================================================================
-- Layer 2: `thole-linalg` IR definitions (3D vectors & rotation matrices)
-- ============================================================================

/-- `libm` extern declarations used by `thole-linalg`. -/
def linalgExterns : List ExternSig :=
  [ { name := "sqrt", rustPath := "f64::sqrt", params := [.f64], ret := .f64 }
  , { name := "sin",  rustPath := "f64::sin",  params := [.f64], ret := .f64 }
  , { name := "cos",  rustPath := "f64::cos",  params := [.f64], ret := .f64 } ]

/-- Helper: `a_x * b_x + a_y * b_y + a_z * b_z`. -/
def dot3Body (a b : Expr .vec3) : Expr .f64 :=
  .addF64
    (.addF64
      (.mulF64 (.vec3Get a 0) (.vec3Get b 0))
      (.mulF64 (.vec3Get a 1) (.vec3Get b 1)))
    (.mulF64 (.vec3Get a 2) (.vec3Get b 2))

/-- Phase 1/3 kernel: `dot3(a, b) -> f64`. -/
def dot3Fn : FnDef :=
  { name   := "dot3"
    doc    := "Dot product of two 3D vectors."
    params := [("a", .vec3), ("b", .vec3)]
    ret    := .f64
    body   := dot3Body (.var "a" .vec3) (.var "b" .vec3) }

/-- Intentionally broken `dot3` (negative test: subtracts z component). -/
def dot3SignBugFn : FnDef :=
  let a := Expr.var "a" .vec3
  let b := Expr.var "b" .vec3
  { name   := "dot3_sign_bug"
    doc    := "Intentionally buggy dot product with flipped z sign (negative test only)."
    params := [("a", .vec3), ("b", .vec3)]
    ret    := .f64
    body   :=
      .subF64
        (.addF64
          (.mulF64 (.vec3Get a 0) (.vec3Get b 0))
          (.mulF64 (.vec3Get a 1) (.vec3Get b 1)))
        (.mulF64 (.vec3Get a 2) (.vec3Get b 2)) }

/-- Phase 1/3 kernel: `norm3(a) -> f64`, reusing `dot3` via `call` and `sqrt` via `externCall`. -/
def norm3Fn : FnDef :=
  { name   := "norm3"
    doc    := "Euclidean norm of a 3D vector (calls `dot3` and `f64::sqrt`)."
    params := [("a", .vec3)]
    ret    := .f64
    body   := .externCall "sqrt" .f64 [arg (.call "dot3" .f64 [arg (.var "a" .vec3), arg (.var "a" .vec3)])] }

/-- `cross3(a, b) -> [f64; 3]`. -/
def cross3Fn : FnDef :=
  let a := Expr.var "a" .vec3
  let b := Expr.var "b" .vec3
  { name   := "cross3"
    doc    := "Cross product of two 3D vectors."
    params := [("a", .vec3), ("b", .vec3)]
    ret    := .vec3
    body   := .vec3Mk
      (.subF64 (.mulF64 (.vec3Get a 1) (.vec3Get b 2))
               (.mulF64 (.vec3Get a 2) (.vec3Get b 1)))
      (.subF64 (.mulF64 (.vec3Get a 2) (.vec3Get b 0))
               (.mulF64 (.vec3Get a 0) (.vec3Get b 2)))
      (.subF64 (.mulF64 (.vec3Get a 0) (.vec3Get b 1))
               (.mulF64 (.vec3Get a 1) (.vec3Get b 0))) }

/-- `normalize3(a) -> [f64; 3]`, reusing `norm3` via `call` and `let`. -/
def normalize3Fn : FnDef :=
  let a := Expr.var "a" .vec3
  let n := Expr.var "n" .f64
  { name   := "normalize3"
    doc    := "Unit vector in the direction of `a` (returns zero vector if `norm3(a) == 0.0`)."
    params := [("a", .vec3)]
    ret    := .vec3
    body   :=
      .letE "n" (.call "norm3" .f64 [arg a])
        (.ifE (.eqF64 n (.litF64 bitsZero))
          (.vec3Mk (.litF64 bitsZero) (.litF64 bitsZero) (.litF64 bitsZero))
          (.vec3Mk
            (.divF64 (.vec3Get a 0) n)
            (.divF64 (.vec3Get a 1) n)
            (.divF64 (.vec3Get a 2) n))) }

/-- `rot_x(angle) -> [[f64; 3]; 3]` using `let s = sin(angle); let c = cos(angle);`. -/
def rotXFn : FnDef :=
  let s := Expr.var "s" .f64
  let c := Expr.var "c" .f64
  { name   := "rot_x"
    doc    := "3x3 rotation matrix around the X axis (angle in radians)."
    params := [("angle", .f64)]
    ret    := .mat3
    body   :=
      .letE "s" (.externCall "sin" .f64 [arg (.var "angle" .f64)])
        (.letE "c" (.externCall "cos" .f64 [arg (.var "angle" .f64)])
          (.mat3Mk
            (.vec3Mk (.litF64 bitsOne)  (.litF64 bitsZero) (.litF64 bitsZero))
            (.vec3Mk (.litF64 bitsZero) c                  (.negF64 s))
            (.vec3Mk (.litF64 bitsZero) s                  c))) }

/-- `rot_y(angle) -> [[f64; 3]; 3]` using `let s = sin(angle); let c = cos(angle);`. -/
def rotYFn : FnDef :=
  let s := Expr.var "s" .f64
  let c := Expr.var "c" .f64
  { name   := "rot_y"
    doc    := "3x3 rotation matrix around the Y axis (angle in radians)."
    params := [("angle", .f64)]
    ret    := .mat3
    body   :=
      .letE "s" (.externCall "sin" .f64 [arg (.var "angle" .f64)])
        (.letE "c" (.externCall "cos" .f64 [arg (.var "angle" .f64)])
          (.mat3Mk
            (.vec3Mk c                  (.litF64 bitsZero) s)
            (.vec3Mk (.litF64 bitsZero) (.litF64 bitsOne)  (.litF64 bitsZero))
            (.vec3Mk (.negF64 s)        (.litF64 bitsZero) c))) }

/-- `rot_z(angle) -> [[f64; 3]; 3]` using `let s = sin(angle); let c = cos(angle);`. -/
def rotZFn : FnDef :=
  let s := Expr.var "s" .f64
  let c := Expr.var "c" .f64
  { name   := "rot_z"
    doc    := "3x3 rotation matrix around the Z axis (angle in radians)."
    params := [("angle", .f64)]
    ret    := .mat3
    body   :=
      .letE "s" (.externCall "sin" .f64 [arg (.var "angle" .f64)])
        (.letE "c" (.externCall "cos" .f64 [arg (.var "angle" .f64)])
          (.mat3Mk
            (.vec3Mk c                  (.negF64 s)        (.litF64 bitsZero))
            (.vec3Mk s                  c                  (.litF64 bitsZero))
            (.vec3Mk (.litF64 bitsZero) (.litF64 bitsZero) (.litF64 bitsOne)))) }

/-- `mat3_transpose(m) -> [[f64; 3]; 3]`. -/
def mat3TransposeFn : FnDef :=
  let m := Expr.var "m" .mat3
  { name   := "mat3_transpose"
    doc    := "Transpose of a row-major 3x3 matrix."
    params := [("m", .mat3)]
    ret    := .mat3
    body   := .mat3Mk
      (.vec3Mk (.vec3Get (.mat3Row m 0) 0) (.vec3Get (.mat3Row m 1) 0) (.vec3Get (.mat3Row m 2) 0))
      (.vec3Mk (.vec3Get (.mat3Row m 0) 1) (.vec3Get (.mat3Row m 1) 1) (.vec3Get (.mat3Row m 2) 1))
      (.vec3Mk (.vec3Get (.mat3Row m 0) 2) (.vec3Get (.mat3Row m 1) 2) (.vec3Get (.mat3Row m 2) 2)) }

/-- `mat3_det(m) -> f64`. -/
def mat3DetFn : FnDef :=
  let m := Expr.var "m" .mat3
  let r0 := Expr.mat3Row m 0
  let r1 := Expr.mat3Row m 1
  let r2 := Expr.mat3Row m 2
  { name   := "mat3_det"
    doc    := "Determinant of a row-major 3x3 matrix."
    params := [("m", .mat3)]
    ret    := .f64
    body   :=
      .addF64
        (.subF64
          (.mulF64 (.vec3Get r0 0)
            (.subF64 (.mulF64 (.vec3Get r1 1) (.vec3Get r2 2))
                     (.mulF64 (.vec3Get r1 2) (.vec3Get r2 1))))
          (.mulF64 (.vec3Get r0 1)
            (.subF64 (.mulF64 (.vec3Get r1 0) (.vec3Get r2 2))
                     (.mulF64 (.vec3Get r1 2) (.vec3Get r2 0)))))
        (.mulF64 (.vec3Get r0 2)
          (.subF64 (.mulF64 (.vec3Get r1 0) (.vec3Get r2 1))
                   (.mulF64 (.vec3Get r1 1) (.vec3Get r2 0)))) }

/-- `mat3_mul_vec3(m, v) -> [f64; 3]`, reusing `dot3` via `call` (zero duplication). -/
def mat3MulVec3Fn : FnDef :=
  let m := Expr.var "m" .mat3
  let v := Expr.var "v" .vec3
  { name   := "mat3_mul_vec3"
    doc    := "Multiplies a row-major 3x3 matrix by a 3D vector (calls `dot3`)."
    params := [("m", .mat3), ("v", .vec3)]
    ret    := .vec3
    body   := .vec3Mk
      (.call "dot3" .f64 [arg (.mat3Row m 0), arg v])
      (.call "dot3" .f64 [arg (.mat3Row m 1), arg v])
      (.call "dot3" .f64 [arg (.mat3Row m 2), arg v]) }

/-- `mat3_mul_mat3(a, b) -> [[f64; 3]; 3]`, reusing `mat3_transpose` and `dot3` via `call`. -/
def mat3MulMat3Fn : FnDef :=
  let a := Expr.var "a" .mat3
  let b := Expr.var "b" .mat3
  let bt := Expr.var "bt" .mat3
  { name   := "mat3_mul_mat3"
    doc    := "Multiplies two row-major 3x3 matrices (calls `mat3_transpose` and `dot3`)."
    params := [("a", .mat3), ("b", .mat3)]
    ret    := .mat3
    body   :=
      .letE "bt" (.call "mat3_transpose" .mat3 [arg b])
        (.mat3Mk
          (.vec3Mk
            (.call "dot3" .f64 [arg (.mat3Row a 0), arg (.mat3Row bt 0)])
            (.call "dot3" .f64 [arg (.mat3Row a 0), arg (.mat3Row bt 1)])
            (.call "dot3" .f64 [arg (.mat3Row a 0), arg (.mat3Row bt 2)]))
          (.vec3Mk
            (.call "dot3" .f64 [arg (.mat3Row a 1), arg (.mat3Row bt 0)])
            (.call "dot3" .f64 [arg (.mat3Row a 1), arg (.mat3Row bt 1)])
            (.call "dot3" .f64 [arg (.mat3Row a 1), arg (.mat3Row bt 2)]))
          (.vec3Mk
            (.call "dot3" .f64 [arg (.mat3Row a 2), arg (.mat3Row bt 0)])
            (.call "dot3" .f64 [arg (.mat3Row a 2), arg (.mat3Row bt 1)])
            (.call "dot3" .f64 [arg (.mat3Row a 2), arg (.mat3Row bt 2)]))) }

/-- Topologically ordered `thole-linalg` DAG module. -/
def linalgModule : Module :=
  { externs := linalgExterns
    fns :=
      [ dot3Fn
      , norm3Fn
      , cross3Fn
      , normalize3Fn
      , rotXFn
      , rotYFn
      , rotZFn
      , mat3TransposeFn
      , mat3DetFn
      , mat3MulVec3Fn
      , mat3MulMat3Fn ] }

end TholeIR
