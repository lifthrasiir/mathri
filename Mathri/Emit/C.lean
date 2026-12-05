/-
The C99 printer for MathriIR. Trusted: each case must print C whose meaning under the build
contract below is the node's meaning in `Exp.evalP` (the table in `Mathri.IR`).

Build contract, enforced by the prelude where C can see it:

* `FLT_EVAL_METHOD == 0`: `float` operations round to binary32 (`#error` otherwise);
* hardware FMA: `__FMA__` or `__ARM_FEATURE_FMA` (`#error` otherwise), so `__builtin_fmaf` is one
  fused instruction and never a library call;
* no contraction: `#pragma STDC FP_CONTRACT OFF`, and the documented flag `-ffp-contract=off`
  for compilers that ignore the pragma (GCC);
* not `-ffast-math` (`#error` on `__FAST_MATH__`);
* round-to-nearest-even, the C default; the functions do not change the environment.

The output calls no library function (`nm -u` of the object is empty): bits move through a union,
`fma` is the builtin.

Lets become `const` locals. A conditional in tail position becomes `if`/`else` with a `return` in
each arm; elsewhere it is `?:`, and lets inside its arms are hoisted before it (every node is pure,
so this changes the work done, not the result).
-/
import Mathri.IR

namespace Mathri.Emit

open Mathri.IR

def Var.idx {Γ : List Ty} {t : Ty} : Var Γ t → Nat
  | .zero => 0
  | .succ i => Var.idx i + 1

def tyC : Ty → String
  | .f32 => "float"
  | .u32 => "uint32_t"
  | .bool => "int"

def hexDigits (n width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (width - s.length) ++ s

/-- The C literal of a finite binary32 word: a hexadecimal float with the same value. -/
def f32Lit (w : Nat) : Except String String :=
  let s := (w >>> 31) % 2
  let e := (w >>> 23) % 256
  let f := w % 8388608
  let sign := if s = 1 then "-" else ""
  if w ≥ 2 ^ 32 then .error s!"word {w} is not 32 bits"
  else if e = 255 then .error s!"word 0x{hexDigits w 8} is not finite"
  else if e = 0 then .ok s!"({sign}0x0.{hexDigits (f * 2) 6}p-126f)"
  else .ok s!"({sign}0x1.{hexDigits (f * 2) 6}p{(e : Int) - 127}f)"

abbrev M := StateT Nat (Except String)

def fresh : M String := do
  let n ← get
  set (n + 1)
  return s!"v{n}"

/-- An expression: the statements to run first, and the C expression. -/
def expr {Γ : List Ty} {t : Ty} : Exp Γ t → List String → M (Array String × String)
  | .var i, ns => return (#[], ns.getD (Var.idx i) "?")
  | .f32 w, _ => return (#[], ← liftM (m := Except String) (f32Lit w))
  | .u32 w, _ => return (#[], s!"0x{hexDigits w.toNat 8}u")
  | .add a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} + {b})")
  | .sub a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} - {b})")
  | .mul a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} * {b})")
  | .fma a b c, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    let (s3, c) ← expr c ns
    return (s1 ++ s2 ++ s3, s!"__builtin_fmaf({a}, {b}, {c})")
  | .neg a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"(-{a})")
  | .abs a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"mathri_float(mathri_bits({a}) & 0x7fffffffu)")
  | .bits a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"mathri_bits({a})")
  | .ofBits a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"mathri_float({a})")
  | .xor a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} ^ {b})")
  | .and a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} & {b})")
  | .shl a n, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"({a} << {n.val})")
  | .lt a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} < {b})")
  | .ite c a b, ns => do
    let (s1, c) ← expr c ns
    let (s2, a) ← expr a ns
    let (s3, b) ← expr b ns
    return (s1 ++ s2 ++ s3, s!"({c} ? {a} : {b})")
  | @Exp.let_ _ s _ e body, ns => do
    let (s1, e) ← expr e ns
    let v ← fresh
    let (s2, r) ← expr body (v :: ns)
    return ((s1.push s!"const {tyC s} {v} = {e};") ++ s2, r)

def indent (xs : Array String) : Array String := xs.map ("  " ++ ·)

/-- An expression in tail position: statements ending in `return`. -/
def tail {Γ : List Ty} {t : Ty} : Exp Γ t → List String → M (Array String)
  | .ite c a b, ns => do
    let (s1, c) ← expr c ns
    let ta ← tail a ns
    let tb ← tail b ns
    return s1 ++ #[s!"if ({c}) \{"] ++ indent ta ++ #["} else {"] ++ indent tb ++ #["}"]
  | @Exp.let_ _ s _ e body, ns => do
    let (s1, e) ← expr e ns
    let v ← fresh
    let tb ← tail body (v :: ns)
    return (s1.push s!"const {tyC s} {v} = {e};") ++ tb
  | e, ns => do
    let (s1, r) ← expr e ns
    return s1.push s!"return {r};"

def prelude : String := "#include <stdint.h>
#include <float.h>

#if !defined(FLT_EVAL_METHOD) || FLT_EVAL_METHOD != 0
#error \"mathri: the proofs assume FLT_EVAL_METHOD == 0\"
#endif
#if !defined(__FMA__) && !defined(__ARM_FEATURE_FMA)
#error \"mathri: hardware FMA required (x86: -mfma or -march=x86-64-v3)\"
#endif
#if defined(__FAST_MATH__)
#error \"mathri: -ffast-math invalidates the proofs\"
#endif
#pragma STDC FP_CONTRACT OFF

static inline uint32_t mathri_bits(float f) {
  union { float f; uint32_t u; } v;
  v.f = f;
  return v.u;
}

static inline float mathri_float(uint32_t u) {
  union { float f; uint32_t u; } v;
  v.u = u;
  return v.f;
}
"

/-- One `float name(float x)` definition. -/
def fn1 (f : Fn1) : Except String String := do
  let (body, _) ← (tail f.body ["x"]).run 0
  return s!"float {f.name}(float x) \{\n" ++ "\n".intercalate (indent body).toList ++ "\n}\n"

end Mathri.Emit
