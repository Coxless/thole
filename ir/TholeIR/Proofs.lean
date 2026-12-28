/-
# TholeIR.Proofs

Complete (axiom-free, hole-free) modular proofs for `TholeIR` kernels.

Key properties proved here:
- **Phase 1 (modular DAG `call` + `externCall`)**: `norm3_eval_eq_modular`
  proves the evaluation of `norm3Fn` using only `dot3`'s specification in
  `fnEnv` and `sqrt`'s specification in `extEnv`, without unfolding `dot3Fn.body`.
- **Phase 2 (`thole-core`)**:
  - `poly_horner_spec` (covers both `poly_horner` and `poly_horner_fma`)
  - `sum_naive_spec` and `sum_lanes4_spec`
  - `sign_change_spec` and `sign_change_or_zero_spec`
  - Negative test theorem: `poly_reversed_bug_ne_spec`
- **Phase 3 (`thole-linalg`)**:
  - `dot3_eval_eq_spec`, `dot3_symm`, `cross3_eval_eq_spec`, `cross3_orth_a`, `cross3_orth_b`
  - `mat3_mul_vec3_eval_eq_modular` (modular over `fnEnv`)
  - `mat3_mul_mat3_eval_eq_modular` (modular over `fnEnv`)
  - `rot_x_eval_eq_modular`, `rot_y_eval_eq_modular`, `rot_z_eval_eq_modular`
  - `rot_x_orth`, `rot_y_orth`, `rot_z_orth` ($R^\top R = I$) assuming $c^2 + s^2 = 1$
  - `rot_x_det`, `rot_y_det`, `rot_z_det` ($\det R = +1$) assuming $c^2 + s^2 = 1$
  - Negative test theorem: `dot3_sign_bug_ne_spec`
-/
import TholeIR.Semantics

namespace TholeIR

-- ============================================================================
-- Phase 1: Modular DAG proof (`dot3` → `norm3`)
-- ============================================================================

/-- `dot3Fn` evaluates to `dot3Spec`. -/
theorem dot3_eval_eq_spec (fnEnv : FnEnv) (extEnv : ExternEnv) (a b : Vec3I) :
    evalExpr fnEnv extEnv ((VarEnv.empty.bindVec3 "a" a).bindVec3 "b" b) dot3Fn.body =
      dot3Spec a b := by
  simp [dot3Fn, dot3Body, dot3Spec, evalExpr, VarEnv.bindVec3, Vec3I.get]

/-- Negative test: `dot3SignBugFn` disagrees with `dot3Spec` on `(0, 0, 1)`. -/
theorem dot3_sign_bug_ne_spec (fnEnv : FnEnv) (extEnv : ExternEnv) :
    evalExpr fnEnv extEnv
      ((VarEnv.empty.bindVec3 "a" ⟨0, 0, 1⟩).bindVec3 "b" ⟨0, 0, 1⟩)
      dot3SignBugFn.body ≠ dot3Spec ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ := by
  simp [dot3SignBugFn, dot3Spec, evalExpr, VarEnv.bindVec3, Vec3I.get]

/--
Modular proof for `norm3Fn`:
Assumes only that `fnEnv "dot3"` satisfies `dot3Spec` and `extEnv "sqrt"`
satisfies `sqrtFn`. Never unfolds `dot3Fn.body`.
-/
theorem norm3_eval_eq_modular
    (fnEnv : FnEnv) (extEnv : ExternEnv) (sqrtFn : Int → Int)
    (hDot : ∀ x y : Vec3I, fnEnv "dot3" [⟨.vec3, x⟩, ⟨.vec3, y⟩] = some ⟨.f64, dot3Spec x y⟩)
    (hSqrt : ∀ t : Int, extEnv "sqrt" [⟨.f64, t⟩] = some ⟨.f64, sqrtFn t⟩)
    (a : Vec3I) :
    evalExpr fnEnv extEnv (VarEnv.empty.bindVec3 "a" a) norm3Fn.body = sqrtFn (dot3Spec a a) := by
  simp [norm3Fn, arg, evalExpr, evalArgs, VarEnv.bindVec3, hDot, hSqrt, castSemVal]

-- ============================================================================
-- Phase 2: `thole-core` proofs (`poly_horner`, `sum_*`, `sign_change`)
-- ============================================================================

private theorem horner_foldl_acc (acc : Int) (cs : List Int) (x : Int) :
    cs.reverse.foldl (fun a c => a * x + c) acc =
      acc * x ^ cs.length + polySpec cs x := by
  induction cs generalizing acc with
  | nil =>
      simp [polySpec]
  | cons c rest ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_cons, polySpec]
      rw [ih acc]
      rw [Int.add_mul, Int.mul_assoc, Int.add_assoc]
      have hpow : x ^ rest.length * x = x ^ (rest.length + 1) := by
        rw [Int.pow_succ]
      rw [hpow, Int.mul_comm (polySpec rest x) x, Int.add_comm (x * polySpec rest x) c]

/-- `poly_horner` (reverse Horner fold) equals `polySpec`. -/
theorem poly_horner_spec (useFma : Bool) (coeffs : List Int) (x : Int) :
    hornerRevFold useFma coeffs x = polySpec coeffs x := by
  unfold hornerRevFold
  have hfn : (fun acc c => if useFma then acc * x + c else acc * x + c) =
      (fun acc c => acc * x + c) := by
    funext acc c; cases useFma <;> rfl
  rw [hfn, horner_foldl_acc]
  simp

/-- Negative test: forward-order Horner disagrees with `polySpec` on `[1, 2]` at `x = 3`. -/
theorem poly_reversed_bug_ne_spec :
    ([1, 2].foldl (fun acc c => acc * 3 + c) 0) ≠ polySpec [1, 2] 3 := by
  decide

private theorem foldl_add_acc (acc : Int) (xs : List Int) :
    xs.foldl (· + ·) acc = acc + sumSpec xs := by
  induction xs generalizing acc with
  | nil => simp [sumSpec]
  | cons x rest ih =>
      simp only [List.foldl_cons, sumSpec]
      rw [ih (acc + x)]
      omega

/-- Naive fold sum equals `sumSpec`. -/
theorem sum_naive_spec (xs : List Int) :
    xs.foldl (· + ·) 0 = sumSpec xs := by
  rw [foldl_add_acc]
  omega

private theorem sumLanes4_go_eq (a0 a1 a2 a3 : Int) (xs : List Int) :
    sumLanes4Spec.go a0 a1 a2 a3 xs = (a0 + a1) + (a2 + a3) + sumSpec xs := by
  match xs with
  | x0 :: x1 :: x2 :: x3 :: rest =>
      unfold sumLanes4Spec.go
      rw [sumLanes4_go_eq (a0 + x0) (a1 + x1) (a2 + x2) (a3 + x3) rest]
      simp only [sumSpec]
      omega
  | [] =>
      unfold sumLanes4Spec.go
      simp [sumSpec]
  | [x0] =>
      unfold sumLanes4Spec.go
      simp [sumSpec]
  | [x0, x1] =>
      unfold sumLanes4Spec.go
      simp [sumSpec]
  | [x0, x1, x2] =>
      unfold sumLanes4Spec.go
      simp [sumSpec]
      omega
termination_by xs.length

/-- 4-lane sum equals `sumSpec`. -/
theorem sum_lanes4_spec (xs : List Int) :
    sumLanes4Spec xs = sumSpec xs := by
  unfold sumLanes4Spec
  rw [sumLanes4_go_eq]
  omega

/-- Strict `sign_change` agrees with `u * v < 0` over `Int`. -/
theorem sign_change_spec (fnEnv : FnEnv) (extEnv : ExternEnv) (u v : Int) :
    evalExpr fnEnv extEnv ((VarEnv.empty.bindF64 "u" u).bindF64 "v" v) signChangeIR =
      decide (u * v < 0) := by
  simp only [signChangeIR, evalExpr, VarEnv.bindF64, decodeLitF64, bitsZero, beq_self_eq_true,
    ↓reduceIte, gt_iff_lt]
  by_cases hu0 : u = 0
  · subst hu0; simp
  · by_cases hv0 : v = 0
    · subst hv0; simp
    · by_cases hu : u < 0 <;> by_cases hv : v < 0
      · have hpos : 0 < u * v := Int.mul_pos_of_neg_of_neg hu hv
        have : ¬ (u * v < 0) := by omega
        have : ¬ (0 < u) := by omega
        have : ¬ (0 < v) := by omega
        simp [*]
      · have hvpos : 0 < v := by omega
        have hneg : u * v < 0 := Int.mul_neg_of_neg_of_pos hu hvpos
        simp [*]
      · have hupos : 0 < u := by omega
        have hneg : u * v < 0 := Int.mul_neg_of_pos_of_neg hupos hv
        simp [*]
      · have hupos : 0 < u := by omega
        have hvpos : 0 < v := by omega
        have hpos : 0 < u * v := Int.mul_pos hupos hvpos
        have : ¬ (u * v < 0) := by omega
        simp [*]

/-- `sign_change_or_zero` agrees with `u * v ≤ 0` over `Int`. -/
theorem sign_change_or_zero_spec (fnEnv : FnEnv) (extEnv : ExternEnv) (u v : Int) :
    evalExpr fnEnv extEnv ((VarEnv.empty.bindF64 "u" u).bindF64 "v" v) signChangeOrZeroIR =
      decide (u * v ≤ 0) := by
  simp only [signChangeOrZeroIR, evalExpr, VarEnv.bindF64, decodeLitF64, bitsZero, beq_self_eq_true,
    ↓reduceIte]
  by_cases hu0 : u = 0
  · subst hu0; simp
  · by_cases hv0 : v = 0
    · subst hv0; simp
    · by_cases hu : u < 0 <;> by_cases hv : v < 0
      · have hpos : 0 < u * v := Int.mul_pos_of_neg_of_neg hu hv
        have : ¬ (u * v ≤ 0) := by omega
        simp [*]
      · have hvpos : 0 < v := by omega
        have hneg : u * v < 0 := Int.mul_neg_of_neg_of_pos hu hvpos
        have hle : u * v ≤ 0 := by omega
        simp [*]
      · have hupos : 0 < u := by omega
        have hneg : u * v < 0 := Int.mul_neg_of_pos_of_neg hupos hv
        have hle : u * v ≤ 0 := by omega
        simp [*]
      · have hupos : 0 < u := by omega
        have hvpos : 0 < v := by omega
        have hpos : 0 < u * v := Int.mul_pos hupos hvpos
        have : ¬ (u * v ≤ 0) := by omega
        simp [*]

-- ============================================================================
-- Phase 3: `thole-linalg` proofs (`vec3`, `mat3`, `rot_x/y/z`)
-- ============================================================================

/-- Dot product is symmetric. -/
theorem dot3_symm (a b : Vec3I) : dot3Spec a b = dot3Spec b a := by
  simp only [dot3Spec]
  rw [Int.mul_comm a.x b.x, Int.mul_comm a.y b.y, Int.mul_comm a.z b.z]

/-- `cross3Fn` evaluates to `cross3Spec`. -/
theorem cross3_eval_eq_spec (fnEnv : FnEnv) (extEnv : ExternEnv) (a b : Vec3I) :
    evalExpr fnEnv extEnv ((VarEnv.empty.bindVec3 "a" a).bindVec3 "b" b) cross3Fn.body =
      cross3Spec a b := by
  simp [cross3Fn, cross3Spec, evalExpr, VarEnv.bindVec3, Vec3I.get]

/-- Cross product is orthogonal to its first argument. -/
theorem cross3_orth_a (a b : Vec3I) : dot3Spec a (cross3Spec a b) = 0 := by
  simp only [dot3Spec, cross3Spec, Int.mul_sub]
  have h1 : a.x * (a.y * b.z) = a.y * (a.x * b.z) := by
    rw [← Int.mul_assoc, Int.mul_comm a.x a.y, Int.mul_assoc]
  have h2 : a.x * (a.z * b.y) = a.z * (a.x * b.y) := by
    rw [← Int.mul_assoc, Int.mul_comm a.x a.z, Int.mul_assoc]
  have h3 : a.y * (a.z * b.x) = a.z * (a.y * b.x) := by
    rw [← Int.mul_assoc, Int.mul_comm a.y a.z, Int.mul_assoc]
  omega

/-- Cross product is orthogonal to its second argument. -/
theorem cross3_orth_b (a b : Vec3I) : dot3Spec b (cross3Spec a b) = 0 := by
  simp only [dot3Spec, cross3Spec, Int.mul_sub]
  have h1 : b.x * (a.y * b.z) = b.z * (a.y * b.x) := by
    rw [← Int.mul_assoc, Int.mul_comm b.x a.y, Int.mul_assoc, Int.mul_comm b.x b.z,
        ← Int.mul_assoc, Int.mul_comm a.y b.z, Int.mul_assoc]
  have h2 : b.x * (a.z * b.y) = b.y * (a.z * b.x) := by
    rw [← Int.mul_assoc, Int.mul_comm b.x a.z, Int.mul_assoc, Int.mul_comm b.x b.y,
        ← Int.mul_assoc, Int.mul_comm a.z b.y, Int.mul_assoc]
  have h3 : b.y * (a.x * b.z) = b.z * (a.x * b.y) := by
    rw [← Int.mul_assoc, Int.mul_comm b.y a.x, Int.mul_assoc, Int.mul_comm b.y b.z,
        ← Int.mul_assoc, Int.mul_comm a.x b.z, Int.mul_assoc]
  omega

/-- Modular proof: `mat3_mul_vec3` matches `mat3MulVec3Spec` using `fnEnv "dot3"`. -/
theorem mat3_mul_vec3_eval_eq_modular
    (fnEnv : FnEnv) (extEnv : ExternEnv)
    (hDot : ∀ x y : Vec3I, fnEnv "dot3" [⟨.vec3, x⟩, ⟨.vec3, y⟩] = some ⟨.f64, dot3Spec x y⟩)
    (m : Mat3I) (v : Vec3I) :
    evalExpr fnEnv extEnv ((VarEnv.empty.bindMat3 "m" m).bindVec3 "v" v) mat3MulVec3Fn.body =
      mat3MulVec3Spec m v := by
  simp [mat3MulVec3Fn, mat3MulVec3Spec, arg, evalExpr, evalArgs, VarEnv.bindMat3, VarEnv.bindVec3,
        Mat3I.row, hDot, castSemVal]

/-- Modular proof: `mat3_mul_mat3` matches `mat3MulMat3Spec` using `fnEnv "mat3_transpose"` and `fnEnv "dot3"`. -/
theorem mat3_mul_mat3_eval_eq_modular
    (fnEnv : FnEnv) (extEnv : ExternEnv)
    (hTr : ∀ x : Mat3I, fnEnv "mat3_transpose" [⟨.mat3, x⟩] = some ⟨.mat3, mat3TransposeSpec x⟩)
    (hDot : ∀ x y : Vec3I, fnEnv "dot3" [⟨.vec3, x⟩, ⟨.vec3, y⟩] = some ⟨.f64, dot3Spec x y⟩)
    (a b : Mat3I) :
    evalExpr fnEnv extEnv ((VarEnv.empty.bindMat3 "a" a).bindMat3 "b" b) mat3MulMat3Fn.body =
      mat3MulMat3Spec a b := by
  simp [mat3MulMat3Fn, mat3MulMat3Spec, arg, evalExpr, evalArgs, VarEnv.bind, VarEnv.bindMat3,
        Mat3I.row, hTr, hDot, castSemVal]

/-- Modular proof: `rot_x` evaluates to `rotXSpec (sinFn θ) (cosFn θ)`. -/
theorem rot_x_eval_eq_modular
    (fnEnv : FnEnv) (extEnv : ExternEnv) (sinFn cosFn : Int → Int)
    (hSin : ∀ θ : Int, extEnv "sin" [⟨.f64, θ⟩] = some ⟨.f64, sinFn θ⟩)
    (hCos : ∀ θ : Int, extEnv "cos" [⟨.f64, θ⟩] = some ⟨.f64, cosFn θ⟩)
    (θ : Int) :
    evalExpr fnEnv extEnv (VarEnv.empty.bindF64 "angle" θ) rotXFn.body =
      rotXSpec (sinFn θ) (cosFn θ) := by
  simp [rotXFn, rotXSpec, arg, evalExpr, evalArgs, VarEnv.bind, VarEnv.bindF64, decodeLitF64,
        bitsZero, bitsOne, hSin, hCos, castSemVal]

/-- Modular proof: `rot_y` evaluates to `rotYSpec (sinFn θ) (cosFn θ)`. -/
theorem rot_y_eval_eq_modular
    (fnEnv : FnEnv) (extEnv : ExternEnv) (sinFn cosFn : Int → Int)
    (hSin : ∀ θ : Int, extEnv "sin" [⟨.f64, θ⟩] = some ⟨.f64, sinFn θ⟩)
    (hCos : ∀ θ : Int, extEnv "cos" [⟨.f64, θ⟩] = some ⟨.f64, cosFn θ⟩)
    (θ : Int) :
    evalExpr fnEnv extEnv (VarEnv.empty.bindF64 "angle" θ) rotYFn.body =
      rotYSpec (sinFn θ) (cosFn θ) := by
  simp [rotYFn, rotYSpec, arg, evalExpr, evalArgs, VarEnv.bind, VarEnv.bindF64, decodeLitF64,
        bitsZero, bitsOne, hSin, hCos, castSemVal]

/-- Modular proof: `rot_z` evaluates to `rotZSpec (sinFn θ) (cosFn θ)`. -/
theorem rot_z_eval_eq_modular
    (fnEnv : FnEnv) (extEnv : ExternEnv) (sinFn cosFn : Int → Int)
    (hSin : ∀ θ : Int, extEnv "sin" [⟨.f64, θ⟩] = some ⟨.f64, sinFn θ⟩)
    (hCos : ∀ θ : Int, extEnv "cos" [⟨.f64, θ⟩] = some ⟨.f64, cosFn θ⟩)
    (θ : Int) :
    evalExpr fnEnv extEnv (VarEnv.empty.bindF64 "angle" θ) rotZFn.body =
      rotZSpec (sinFn θ) (cosFn θ) := by
  simp [rotZFn, rotZSpec, arg, evalExpr, evalArgs, VarEnv.bind, VarEnv.bindF64, decodeLitF64,
        bitsZero, bitsOne, hSin, hCos, castSemVal]

/-- Orthogonality of `rot_x`: `Rᵀ * R = I`, assuming `c * c + s * s = 1`. -/
theorem rot_x_orth (s c : Int) (h : c * c + s * s = 1) :
    mat3MulMat3Spec (mat3TransposeSpec (rotXSpec s c)) (rotXSpec s c) = mat3Identity := by
  have hcs : c * (-s) + s * c = 0 := by rw [Int.mul_neg, Int.mul_comm s c]; omega
  have hsc : (-s) * c + c * s = 0 := by rw [Int.neg_mul, Int.mul_comm s c]; omega
  have hneg : (-s) * (-s) + c * c = 1 := by rw [Int.neg_mul_neg]; omega
  simp [mat3MulMat3Spec, mat3TransposeSpec, rotXSpec, dot3Spec, mat3Identity,
        h, hcs, hsc, hneg]

/-- Orthogonality of `rot_y`: `Rᵀ * R = I`, assuming `c * c + s * s = 1`. -/
theorem rot_y_orth (s c : Int) (h : c * c + s * s = 1) :
    mat3MulMat3Spec (mat3TransposeSpec (rotYSpec s c)) (rotYSpec s c) = mat3Identity := by
  have hcs : c * s + (-s) * c = 0 := by rw [Int.neg_mul, Int.mul_comm s c]; omega
  have hsc : s * c + c * (-s) = 0 := by rw [Int.mul_neg, Int.mul_comm s c]; omega
  have hcneg : c * c + (-s) * (-s) = 1 := by rw [Int.neg_mul_neg]; omega
  have hsc1 : s * s + c * c = 1 := by omega
  simp [mat3MulMat3Spec, mat3TransposeSpec, rotYSpec, dot3Spec, mat3Identity,
        hcs, hsc, hcneg, hsc1]

/-- Orthogonality of `rot_z`: `Rᵀ * R = I`, assuming `c * c + s * s = 1`. -/
theorem rot_z_orth (s c : Int) (h : c * c + s * s = 1) :
    mat3MulMat3Spec (mat3TransposeSpec (rotZSpec s c)) (rotZSpec s c) = mat3Identity := by
  have hcs : c * (-s) + s * c = 0 := by rw [Int.mul_neg, Int.mul_comm s c]; omega
  have hsc : (-s) * c + c * s = 0 := by rw [Int.neg_mul, Int.mul_comm s c]; omega
  have hneg : (-s) * (-s) + c * c = 1 := by rw [Int.neg_mul_neg]; omega
  simp [mat3MulMat3Spec, mat3TransposeSpec, rotZSpec, dot3Spec, mat3Identity,
        h, hcs, hsc, hneg]

/-- Determinant of `rot_x` is `+1`, assuming `c * c + s * s = 1`. -/
theorem rot_x_det (s c : Int) (h : c * c + s * s = 1) :
    mat3DetSpec (rotXSpec s c) = 1 := by
  simp only [mat3DetSpec, rotXSpec]
  rw [Int.neg_mul]
  omega

/-- Determinant of `rot_y` is `+1`, assuming `c * c + s * s = 1`. -/
theorem rot_y_det (s c : Int) (h : c * c + s * s = 1) :
    mat3DetSpec (rotYSpec s c) = 1 := by
  simp [mat3DetSpec, rotYSpec, h]

/-- Determinant of `rot_z` is `+1`, assuming `c * c + s * s = 1`. -/
theorem rot_z_det (s c : Int) (h : c * c + s * s = 1) :
    mat3DetSpec (rotZSpec s c) = 1 := by
  simp [mat3DetSpec, rotZSpec, Int.neg_mul, h]

end TholeIR
