/-
# TholeIR.Semantics

Zero-dependency mathematical semantics for `TholeIR`.

Uses modular `fnEnv` and `externEnv` environments so proofs of a caller `A`
that invokes callee `B` via `call` reuse `B`'s specification theorem rather
than unfolding `B`'s body.
-/
import TholeIR.IR

namespace TholeIR

/-- Exact 3D vector over `Int` (used for algebraic/structural proofs without Mathlib). -/
structure Vec3I where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq, Inhabited

/-- Exact row-major 3x3 matrix over `Int`. -/
structure Mat3I where
  r0 : Vec3I
  r1 : Vec3I
  r2 : Vec3I
  deriving Repr, DecidableEq, Inhabited

def Vec3I.get (v : Vec3I) : Fin 3 → Int
  | ⟨0, _⟩ => v.x
  | ⟨1, _⟩ => v.y
  | ⟨2, _⟩ => v.z

def Mat3I.row (m : Mat3I) : Fin 3 → Vec3I
  | ⟨0, _⟩ => m.r0
  | ⟨1, _⟩ => m.r1
  | ⟨2, _⟩ => m.r2

/-- Semantic domain for each IR type (exact integer arithmetic). -/
abbrev SemTy : Ty → Type
  | .f64  => Int
  | .bool => Bool
  | .vec3 => Vec3I
  | .mat3 => Mat3I

/-- Typed dynamic value for heterogeneous `fnEnv` / `externEnv` calls. -/
abbrev SemVal := Sigma SemTy

/-- Environment mapping variable names to semantic values. -/
structure VarEnv where
  getF64  : String → Int
  getBool : String → Bool
  getVec3 : String → Vec3I
  getMat3 : String → Mat3I

def VarEnv.empty : VarEnv :=
  { getF64  := fun _ => 0
    getBool := fun _ => false
    getVec3 := fun _ => ⟨0, 0, 0⟩
    getMat3 := fun _ => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩ }

def VarEnv.bindF64 (env : VarEnv) (name : String) (v : Int) : VarEnv :=
  { env with getF64 := fun n => if n == name then v else env.getF64 n }

def VarEnv.bindBool (env : VarEnv) (name : String) (v : Bool) : VarEnv :=
  { env with getBool := fun n => if n == name then v else env.getBool n }

def VarEnv.bindVec3 (env : VarEnv) (name : String) (v : Vec3I) : VarEnv :=
  { env with getVec3 := fun n => if n == name then v else env.getVec3 n }

def VarEnv.bindMat3 (env : VarEnv) (name : String) (v : Mat3I) : VarEnv :=
  { env with getMat3 := fun n => if n == name then v else env.getMat3 n }

def VarEnv.bind (env : VarEnv) (name : String) : {t : Ty} → SemTy t → VarEnv
  | .f64,  v => env.bindF64 name v
  | .bool, v => env.bindBool name v
  | .vec3, v => env.bindVec3 name v
  | .mat3, v => env.bindMat3 name v

/-- Environment of generated sibling function specifications (modular DAG calls). -/
abbrev FnEnv := String → List SemVal → Option SemVal

/-- Environment of external primitive specifications (`sin`, `cos`, `sqrt`, ...). -/
abbrev ExternEnv := String → List SemVal → Option SemVal

/-- Exact semantic value of an IR literal (0.0, 1.0, 2.0 supported directly). -/
def decodeLitF64 (bits : UInt64) : Int :=
  if bits == bitsZero then 0
  else if bits == bitsOne then 1
  else if bits == bitsTwo then 2
  else 0

/-- Safe extraction from a `SemVal` matching expected `Ty`. -/
def castSemVal (t : Ty) (v : SemVal) : SemTy t :=
  match t, v with
  | .f64,  ⟨.f64,  x⟩ => x
  | .bool, ⟨.bool, x⟩ => x
  | .vec3, ⟨.vec3, x⟩ => x
  | .mat3, ⟨.mat3, x⟩ => x
  | .f64,  _ => 0
  | .bool, _ => false
  | .vec3, _ => ⟨0, 0, 0⟩
  | .mat3, _ => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

/-- Default value for a semantic type (fallback when an env lookup misses). -/
def defaultSem : (t : Ty) → SemTy t
  | .f64  => 0
  | .bool => false
  | .vec3 => ⟨0, 0, 0⟩
  | .mat3 => ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

mutual
/-- Exact modular evaluator for `Expr`.
`call` looks up `fnEnv` (without unfolding the callee's body);
`externCall` looks up `externEnv`. -/
def evalExpr (fnEnv : FnEnv) (extEnv : ExternEnv) (env : VarEnv) : {t : Ty} → Expr t → SemTy t
  | _, .var name .f64  => env.getF64 name
  | _, .var name .bool => env.getBool name
  | _, .var name .vec3 => env.getVec3 name
  | _, .var name .mat3 => env.getMat3 name
  | _, .litF64 bits    => decodeLitF64 bits
  | _, .litBool b      => b
  | _, .addF64 a b     => evalExpr fnEnv extEnv env a + evalExpr fnEnv extEnv env b
  | _, .subF64 a b     => evalExpr fnEnv extEnv env a - evalExpr fnEnv extEnv env b
  | _, .mulF64 a b     => evalExpr fnEnv extEnv env a * evalExpr fnEnv extEnv env b
  | _, .divF64 a b     => evalExpr fnEnv extEnv env a / evalExpr fnEnv extEnv env b
  | _, .negF64 a       => -(evalExpr fnEnv extEnv env a)
  | _, .fmaF64 a b c   => evalExpr fnEnv extEnv env a * evalExpr fnEnv extEnv env b + evalExpr fnEnv extEnv env c
  | _, .absF64 a       => Int.ofNat (evalExpr fnEnv extEnv env a).natAbs
  | _, .eqF64 a b      => evalExpr fnEnv extEnv env a == evalExpr fnEnv extEnv env b
  | _, .ltF64 a b      => evalExpr fnEnv extEnv env a < evalExpr fnEnv extEnv env b
  | _, .gtF64 a b      => evalExpr fnEnv extEnv env a > evalExpr fnEnv extEnv env b
  | _, .andBool a b    => evalExpr fnEnv extEnv env a && evalExpr fnEnv extEnv env b
  | _, .orBool a b     => evalExpr fnEnv extEnv env a || evalExpr fnEnv extEnv env b
  | _, .notBool a      => !(evalExpr fnEnv extEnv env a)
  | _, .neBool a b     => evalExpr fnEnv extEnv env a != evalExpr fnEnv extEnv env b
  | _, .letE name v b  =>
      let val := evalExpr fnEnv extEnv env v
      evalExpr fnEnv extEnv (env.bind name val) b
  | _, .ifE c thn els  =>
      if evalExpr fnEnv extEnv env c then
        evalExpr fnEnv extEnv env thn
      else
        evalExpr fnEnv extEnv env els
  | _, .vec3Mk x y z   =>
      ⟨evalExpr fnEnv extEnv env x, evalExpr fnEnv extEnv env y, evalExpr fnEnv extEnv env z⟩
  | _, .vec3Get v i    => (evalExpr fnEnv extEnv env v).get i
  | _, .mat3Mk r0 r1 r2 =>
      ⟨evalExpr fnEnv extEnv env r0, evalExpr fnEnv extEnv env r1, evalExpr fnEnv extEnv env r2⟩
  | _, .mat3Row m i    => (evalExpr fnEnv extEnv env m).row i
  | _, .call name ret args =>
      match fnEnv name (evalArgs fnEnv extEnv env args) with
      | some v => castSemVal ret v
      | none   => defaultSem ret
  | _, .externCall name ret args =>
      match extEnv name (evalArgs fnEnv extEnv env args) with
      | some v => castSemVal ret v
      | none   => defaultSem ret

def evalArgs (fnEnv : FnEnv) (extEnv : ExternEnv) (env : VarEnv) : List (Sigma Expr) → List SemVal
  | [] => []
  | ⟨t, e⟩ :: rest => ⟨t, evalExpr fnEnv extEnv env e⟩ :: evalArgs fnEnv extEnv env rest
end

-- ============================================================================
-- Reference Mathematical Specifications (independent of IR)
-- ============================================================================

/-- Reference polynomial evaluation (ascending coefficients: `c[0] + c[1]*x + ...`). -/
def polySpec : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polySpec cs x

/-- Horner reverse fold over a list of coefficients (matching generated `poly_horner`). -/
def hornerRevFold (useFma : Bool) (coeffs : List Int) (x : Int) : Int :=
  coeffs.reverse.foldl (fun acc c => if useFma then acc * x + c else acc * x + c) 0

/-- Exact Chebyshev polynomial of the first kind `T_k(x)`. -/
def chebT : Nat → Int → Int
  | 0, _     => 1
  | 1, x     => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Reference Chebyshev series `sum_{k} c[k] * T_k(x)`. -/
def chebSeriesSpec (coeffs : List Int) (x : Int) : Int :=
  let rec go (k : Nat) : List Int → Int
    | []      => 0
    | c :: cs => c * chebT k x + go (k + 1) cs
  go 0 coeffs

/-- Exact sum specification. -/
def sumSpec : List Int → Int
  | []      => 0
  | x :: xs => x + sumSpec xs

/-- 4-lane sum specification. -/
def sumLanes4Spec (xs : List Int) : Int :=
  let rec go (a0 a1 a2 a3 : Int) : List Int → Int
    | x0 :: x1 :: x2 :: x3 :: rest =>
        go (a0 + x0) (a1 + x1) (a2 + x2) (a3 + x3) rest
    | rest => (a0 + a1) + (a2 + a3) + rest.foldl (· + ·) 0
  go 0 0 0 0 xs

/-- Reference dot product. -/
def dot3Spec (a b : Vec3I) : Int :=
  a.x * b.x + a.y * b.y + a.z * b.z

/-- Reference cross product. -/
def cross3Spec (a b : Vec3I) : Vec3I :=
  ⟨a.y * b.z - a.z * b.y,
   a.z * b.x - a.x * b.z,
   a.x * b.y - a.y * b.x⟩

/-- Reference matrix transpose. -/
def mat3TransposeSpec (m : Mat3I) : Mat3I :=
  ⟨⟨m.r0.x, m.r1.x, m.r2.x⟩,
   ⟨m.r0.y, m.r1.y, m.r2.y⟩,
   ⟨m.r0.z, m.r1.z, m.r2.z⟩⟩

/-- Reference 3x3 determinant. -/
def mat3DetSpec (m : Mat3I) : Int :=
  m.r0.x * (m.r1.y * m.r2.z - m.r1.z * m.r2.y)
  - m.r0.y * (m.r1.x * m.r2.z - m.r1.z * m.r2.x)
  + m.r0.z * (m.r1.x * m.r2.y - m.r1.y * m.r2.x)

/-- Reference matrix-vector product. -/
def mat3MulVec3Spec (m : Mat3I) (v : Vec3I) : Vec3I :=
  ⟨dot3Spec m.r0 v, dot3Spec m.r1 v, dot3Spec m.r2 v⟩

/-- Reference matrix-matrix product. -/
def mat3MulMat3Spec (a b : Mat3I) : Mat3I :=
  let bt := mat3TransposeSpec b
  ⟨⟨dot3Spec a.r0 bt.r0, dot3Spec a.r0 bt.r1, dot3Spec a.r0 bt.r2⟩,
   ⟨dot3Spec a.r1 bt.r0, dot3Spec a.r1 bt.r1, dot3Spec a.r1 bt.r2⟩,
   ⟨dot3Spec a.r2 bt.r0, dot3Spec a.r2 bt.r1, dot3Spec a.r2 bt.r2⟩⟩

/-- Exact 3x3 identity matrix. -/
def mat3Identity : Mat3I :=
  ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

/-- Exact rotation matrix around X for given `(s, c)`. -/
def rotXSpec (s c : Int) : Mat3I :=
  ⟨⟨1, 0, 0⟩, ⟨0, c, -s⟩, ⟨0, s, c⟩⟩

/-- Exact rotation matrix around Y for given `(s, c)`. -/
def rotYSpec (s c : Int) : Mat3I :=
  ⟨⟨c, 0, s⟩, ⟨0, 1, 0⟩, ⟨-s, 0, c⟩⟩

/-- Exact rotation matrix around Z for given `(s, c)`. -/
def rotZSpec (s c : Int) : Mat3I :=
  ⟨⟨c, -s, 0⟩, ⟨s, c, 0⟩, ⟨0, 0, 1⟩⟩

end TholeIR
