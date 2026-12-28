/-
# TholeIR.CodegenRust

Pure Rust code emitter for `TholeIR` (TCB / **Assumed**).

Guarantees by construction (verified by unit/diff/negative tests and `rustc`):
- Zero external dependencies
- Zero `unsafe`
- Zero compiler warnings (including `missing_docs` and unused variables)
- Explicit parenthesization on all binary expressions
- Exact IEEE 754 bit-pattern literals (`f64::from_bits(0x...)`)
- DAG `Module`s emit each `FnDef` **exactly once** and call siblings with
  normal Rust function calls (no AST inlining/duplication).
-/
import TholeIR.IR

namespace TholeIR

/-- Rust type string for an IR type. -/
def tyToRust : Ty → String
  | .f64  => "f64"
  | .bool => "bool"
  | .vec3 => "[f64; 3]"
  | .mat3 => "[[f64; 3]; 3]"

/-- Format a 64-bit IEEE 754 bit pattern as a 16-hex-digit Rust literal. -/
def hexPad16 (bits : UInt64) : String :=
  let digits := Nat.toDigits 16 bits.toNat
  let pad := List.replicate (16 - digits.length) '0'
  "0x" ++ String.ofList (pad ++ digits)

/-- Emit a `f64` literal preserving its exact IEEE 754 bit pattern. -/
def emitLitF64 (bits : UInt64) : String :=
  if bits == bitsZero then "0.0_f64"
  else if bits == bitsOne then "1.0_f64"
  else if bits == bitsTwo then "2.0_f64"
  else s!"f64::from_bits({hexPad16 bits})"

/-- Look up an `ExternSig` Rust path by name. -/
def lookupExternPath (externs : List ExternSig) (name : String) : String :=
  match externs.find? (fun e => e.name == name) with
  | some sig => sig.rustPath
  | none     => name

mutual
/-- Emit an IR expression as a Rust expression string with explicit parentheses. -/
def emitExprRust (externs : List ExternSig) : {t : Ty} → Expr t → String
  | _, .var name _       => name
  | _, .litF64 bits      => emitLitF64 bits
  | _, .litBool true     => "true"
  | _, .litBool false    => "false"
  | _, .addF64 a b       => s!"({emitExprRust externs a} + {emitExprRust externs b})"
  | _, .subF64 a b       => s!"({emitExprRust externs a} - {emitExprRust externs b})"
  | _, .mulF64 a b       => s!"({emitExprRust externs a} * {emitExprRust externs b})"
  | _, .divF64 a b       => s!"({emitExprRust externs a} / {emitExprRust externs b})"
  | _, .negF64 a         => s!"(-{emitExprRust externs a})"
  | _, .fmaF64 a b c     => s!"({emitExprRust externs a}).mul_add({emitExprRust externs b}, {emitExprRust externs c})"
  | _, .absF64 a         => s!"({emitExprRust externs a}).abs()"
  | _, .eqF64 a b        => s!"({emitExprRust externs a} == {emitExprRust externs b})"
  | _, .ltF64 a b        => s!"({emitExprRust externs a} < {emitExprRust externs b})"
  | _, .gtF64 a b        => s!"({emitExprRust externs a} > {emitExprRust externs b})"
  | _, .andBool a b      => s!"({emitExprRust externs a} && {emitExprRust externs b})"
  | _, .orBool a b       => s!"({emitExprRust externs a} || {emitExprRust externs b})"
  | _, .notBool a        => s!"(!{emitExprRust externs a})"
  | _, .neBool a b       => s!"({emitExprRust externs a} != {emitExprRust externs b})"
  | _, .letE name val body =>
      s!"\{\n        let {name} = {emitExprRust externs val};\n        {emitExprRust externs body}\n    }"
  | _, .ifE cond thn els =>
      s!"if {emitExprRust externs cond} \{\n        {emitExprRust externs thn}\n    } else \{\n        {emitExprRust externs els}\n    }"
  | _, .vec3Mk x y z     =>
      s!"[{emitExprRust externs x}, {emitExprRust externs y}, {emitExprRust externs z}]"
  | _, .vec3Get v i      =>
      s!"{emitExprRust externs v}[{i.val}]"
  | _, .mat3Mk r0 r1 r2  =>
      s!"[\n        {emitExprRust externs r0},\n        {emitExprRust externs r1},\n        {emitExprRust externs r2},\n    ]"
  | _, .mat3Row m i      =>
      s!"{emitExprRust externs m}[{i.val}]"
  | _, .call fnName _ args =>
      let argStr := String.intercalate ", " (emitArgsRust externs args)
      s!"{fnName}({argStr})"
  | _, .externCall fnName _ args =>
      let path := lookupExternPath externs fnName
      let argStr := String.intercalate ", " (emitArgsRust externs args)
      s!"{path}({argStr})"

def emitArgsRust (externs : List ExternSig) : List (Sigma Expr) → List String
  | [] => []
  | ⟨_, e⟩ :: rest => emitExprRust externs e :: emitArgsRust externs rest
end

/-- Format a Rust function parameter list. -/
def emitParamsRust (params : List (String × Ty)) : String :=
  String.intercalate ", " (params.map fun (n, t) => s!"{n}: {tyToRust t}")

/-- Emit a single `FnDef` as a documented, `#[inline]` pure Rust function. -/
def emitFnDefRust (externs : List ExternSig) (fn : FnDef) : String :=
  let body := emitExprRust externs fn.body
  s!"/// {fn.doc}\n#[inline]\npub fn {fn.name}({emitParamsRust fn.params}) -> {tyToRust fn.ret} \{\n    {body}\n}\n"

/-- Emit a `SliceKernel` as a documented, `#[inline]` pure Rust function. -/
def emitSliceKernelRust (externs : List ExternSig) (k : SliceKernel) : String :=
  match k with
  | .polyFold name doc dir accName elemName init step =>
      let iterExpr := match dir with
        | .rev => "coeffs.iter().rev()"
        | .fwd => "coeffs.iter()"
      let initStr := emitExprRust externs init
      let stepStr := emitExprRust externs step
      s!"/// {doc}\n#[inline]\npub fn {name}(coeffs: &[f64], x: f64) -> f64 \{\n" ++
      s!"    let mut {accName} = {initStr};\n" ++
      s!"    for &{elemName} in {iterExpr} \{\n" ++
      s!"        {accName} = {stepStr};\n" ++
      s!"    }\n" ++
      s!"    {accName}\n" ++
      s!"}\n"
  | .chebyshev name doc =>
      s!"/// {doc}\n#[inline]\npub fn {name}(coeffs: &[f64], x: f64) -> f64 \{\n" ++
      s!"    let n = coeffs.len();\n" ++
      s!"    if n == 0 \{\n" ++
      s!"        return 0.0;\n" ++
      s!"    }\n" ++
      s!"    if n == 1 \{\n" ++
      s!"        return coeffs[0];\n" ++
      s!"    }\n" ++
      s!"    let two_x = 2.0 * x;\n" ++
      s!"    let mut b_kp2 = 0.0_f64;\n" ++
      s!"    let mut b_kp1 = 0.0_f64;\n" ++
      s!"    for &c in coeffs[1..].iter().rev() \{\n" ++
      s!"        let b_k = (two_x * b_kp1 - b_kp2) + c;\n" ++
      s!"        b_kp2 = b_kp1;\n" ++
      s!"        b_kp1 = b_k;\n" ++
      s!"    }\n" ++
      s!"    (x * b_kp1 - b_kp2) + coeffs[0]\n" ++
      s!"}\n"
  | .sumFold name doc accName elemName init _step =>
      let initStr := emitExprRust externs init
      s!"/// {doc}\n#[inline]\npub fn {name}(xs: &[f64]) -> f64 \{\n" ++
      s!"    let mut {accName} = {initStr};\n" ++
      s!"    for &{elemName} in xs \{\n" ++
      s!"        {accName} += {elemName};\n" ++
      s!"    }\n" ++
      s!"    {accName}\n" ++
      s!"}\n"
  | .sumLanes4 name doc init _step =>
      let z := emitExprRust externs init
      s!"/// {doc}\n#[inline]\npub fn {name}(xs: &[f64]) -> f64 \{\n" ++
      s!"    let mut a0 = {z};\n" ++
      s!"    let mut a1 = {z};\n" ++
      s!"    let mut a2 = {z};\n" ++
      s!"    let mut a3 = {z};\n" ++
      s!"    let (chunks, rem) = xs.as_chunks::<4>();\n" ++
      s!"    for c in chunks \{\n" ++
      s!"        a0 += c[0];\n" ++
      s!"        a1 += c[1];\n" ++
      s!"        a2 += c[2];\n" ++
      s!"        a3 += c[3];\n" ++
      s!"    }\n" ++
      s!"    let mut tail = {z};\n" ++
      s!"    for &x in rem \{\n" ++
      s!"        tail += x;\n" ++
      s!"    }\n" ++
      s!"    (((a0 + a1) + (a2 + a3)) + tail)\n" ++
      s!"}\n"
  | .sumNeumaier name doc =>
      s!"/// {doc}\n#[inline]\npub fn {name}(xs: &[f64]) -> f64 \{\n" ++
      s!"    let mut sum = 0.0_f64;\n" ++
      s!"    let mut c = 0.0_f64;\n" ++
      s!"    for &x in xs \{\n" ++
      s!"        let t = sum + x;\n" ++
      s!"        if sum.abs() >= x.abs() \{\n" ++
      s!"            c += (sum - t) + x;\n" ++
      s!"        } else \{\n" ++
      s!"            c += (x - t) + sum;\n" ++
      s!"        }\n" ++
      s!"        sum = t;\n" ++
      s!"    }\n" ++
      s!"    sum + c\n" ++
      s!"}\n"
  | .sumNeumaierLanes4 name doc =>
      s!"/// {doc}\n#[inline]\npub fn {name}(xs: &[f64]) -> f64 \{\n" ++
      s!"    let mut s = [0.0_f64; 4];\n" ++
      s!"    let mut c = [0.0_f64; 4];\n" ++
      s!"    let (chunks, rem) = xs.as_chunks::<4>();\n" ++
      s!"    for chunk in chunks \{\n" ++
      s!"        for i in 0..4 \{\n" ++
      s!"            let x = chunk[i];\n" ++
      s!"            let t = s[i] + x;\n" ++
      s!"            if s[i].abs() >= x.abs() \{\n" ++
      s!"                c[i] += (s[i] - t) + x;\n" ++
      s!"            } else \{\n" ++
      s!"                c[i] += (x - t) + s[i];\n" ++
      s!"            }\n" ++
      s!"            s[i] = t;\n" ++
      s!"        }\n" ++
      s!"    }\n" ++
      s!"    let mut tail = 0.0_f64;\n" ++
      s!"    let mut tc = 0.0_f64;\n" ++
      s!"    for &x in rem \{\n" ++
      s!"        let t = tail + x;\n" ++
      s!"        if tail.abs() >= x.abs() \{\n" ++
      s!"            tc += (tail - t) + x;\n" ++
      s!"        } else \{\n" ++
      s!"            tc += (x - t) + tail;\n" ++
      s!"        }\n" ++
      s!"        tail = t;\n" ++
      s!"    }\n" ++
      s!"    let mut out_s = tail;\n" ++
      s!"    let mut out_c = tc;\n" ++
      s!"    for &x in &s \{\n" ++
      s!"        let t = out_s + x;\n" ++
      s!"        if out_s.abs() >= x.abs() \{\n" ++
      s!"            out_c += (out_s - t) + x;\n" ++
      s!"        } else \{\n" ++
      s!"            out_c += (x - t) + out_s;\n" ++
      s!"        }\n" ++
      s!"        out_s = t;\n" ++
      s!"    }\n" ++
      s!"    out_s + (out_c + ((c[0] + c[1]) + (c[2] + c[3])))\n" ++
      s!"}\n"

/-- File header for generated pure Rust kernel modules. -/
def generatedHeader (moduleLabel : String) : String :=
  s!"// @generated by `ir` (`lake exe thole-ir`). Do not edit by hand.\n" ++
  s!"// Module: {moduleLabel}\n" ++
  s!"// Pure Rust: zero external dependencies, zero `unsafe`, zero warnings.\n\n"

/-- Emit an entire DAG `Module` (plus optional slice kernels) as a pure Rust file. -/
def emitModuleRust (moduleLabel : String) (mod : Module) (slices : List SliceKernel := []) : String :=
  let fnBlocks := mod.fns.map (emitFnDefRust mod.externs)
  let sliceBlocks := slices.map (emitSliceKernelRust mod.externs)
  generatedHeader moduleLabel ++ String.intercalate "\n" (sliceBlocks ++ fnBlocks)

end TholeIR
