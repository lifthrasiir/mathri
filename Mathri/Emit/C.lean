/-
The C99 printer for MathriIR. Trusted: each case must print C whose meaning under the build
contract below is the node's meaning in `Exp.evalP` (the table in `Mathri.IR`).

Build contract, enforced by the prelude where C can see it:

* `FLT_EVAL_METHOD == 0`: `float` operations round to binary32 (`#error` otherwise);
* hardware FMA: `__FMA__` or `__ARM_FEATURE_FMA` (`#error` otherwise), so `__builtin_fmaf` and
  `__builtin_fma` are one fused instruction and never a library call;
* no contraction: `#pragma STDC FP_CONTRACT OFF`, and the documented flag `-ffp-contract=off`
  for compilers that ignore the pragma (GCC);
* not `-ffast-math` (`#error` on `__FAST_MATH__`);
* round-to-nearest-even, the C default; the functions do not change the environment.

* `int` no wider than 32 bits (`#error` otherwise), so `uint32_t` arithmetic is not promoted to a
  signed type and wraps modulo `2^32`;
* integer-to-float conversion rounds like IEEE 754 convertFromInt (C99 Annex F; one instruction on
  x86-64 and AArch64).

The output calls no library function (`nm -u` of the object is empty): bits move through a union,
`fma` is the builtin.

Lets become `const` locals, and a let whose variable no printed code reads is dropped (the body is
printed first, so a chain of dead lets goes as a whole); tables become `static const` arrays at the top of the function, one per
distinct table. A conditional in tail position becomes `if`/`else` with a `return` in
each arm; elsewhere it is `?:` when its arms are plain expressions, and otherwise `if`/`else`
assigning a local, so that only the arm taken does its work (every node is pure, so the choice
changes the work done, not the result).
-/
import Mathri.IR

namespace Mathri.Emit

open Mathri.IR

def Var.idx {Γ : List Ty} {t : Ty} : Var Γ t → Nat
  | .zero => 0
  | .succ i => Var.idx i + 1

def hexDigits (n width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (width - s.length) ++ s

def tyC : Ty → Except String String
  | .f32 => .ok "float"
  | .f64 => .ok "double"
  | .bv 32 => .ok "uint32_t"
  | .bv 64 => .ok "uint64_t"
  | .bv n => .error s!"no C type for {n}-bit words"
  | .bool => .ok "int"

/-- The width of a word type the printer accepts. -/
def wordC (n : Nat) : Except String Unit :=
  if n = 32 ∨ n = 64 then .ok () else .error s!"no C type for {n}-bit words"

/-- An unsigned literal of a word type. -/
def wordLit (n : Nat) (w : BitVec n) : Except String String := do
  wordC n
  return if n = 32 then s!"0x{hexDigits w.toNat 8}u" else s!"UINT64_C(0x{hexDigits w.toNat 16})"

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

/-- The C literal of a finite binary64 word: a hexadecimal double with the same value. -/
def f64Lit (w : Nat) : Except String String :=
  let s := (w >>> 63) % 2
  let e := (w >>> 52) % 2048
  let f := w % 2 ^ 52
  let sign := if s = 1 then "-" else ""
  if w ≥ 2 ^ 64 then .error s!"word {w} is not 64 bits"
  else if e = 2047 then .error s!"word 0x{hexDigits w 16} is not finite"
  else if e = 0 then .ok s!"({sign}0x0.{hexDigits f 13}p-1022)"
  else .ok s!"({sign}0x1.{hexDigits f 13}p{(e : Int) - 1023})"

/-- The printer's state: the next fresh name, and the tables printed so far as
`(contents, name, declaration)`. -/
structure St where
  n : Nat := 0
  tabs : Array (String × String × String) := #[]
  /-- The variables read by the code printed so far. -/
  used : Std.HashSet String := {}

abbrev M := StateT St (Except String)

def fresh : M String := do
  let st ← get
  set { st with n := st.n + 1 }
  return s!"v{st.n}"

/-- The name of the `static const` table with these entries: a table is printed once per
function, however often the program reads it. -/
def table (t : String) (len : Nat) (lits : List String) : M String := do
  let key := s!"{t}[{len}] = \{{", ".intercalate lits}}"
  if let some (_, v, _) := (← get).tabs.find? (·.1 == key) then return v
  let v ← fresh
  modify fun st => { st with tabs := st.tabs.push (key, v, s!"static const {t} {v}[{len}] = \{{", ".intercalate lits}};") }
  return v

/-- A binary operator on words of `n` bits. -/
def binop (n : Nat) (op a b : String) : M String := do
  liftM (m := Except String) (wordC n)
  return s!"({a} {op} {b})"

/-- A shift of a word of `n` bits by a constant. -/
def shift (n : Nat) (op a : String) (k : Nat) : M String := do
  liftM (m := Except String) (wordC n)
  if k ≥ n then throw s!"shift by {k} of a {n}-bit word"
  return s!"({a} {op} {k})"

def indent (xs : Array String) : Array String := xs.map ("  " ++ ·)

/-- Whether the variable `n` (de Bruijn) occurs in the expression. -/
def uses {Γ : List Ty} {t : Ty} : Exp Γ t → Nat → Bool
  | .var i, n => Var.idx i == n
  | .f32 _, _ | .word _, _ | .f64 _, _ => false
  | .add a b, n | .sub a b, n | .mul a b, n | .xor a b, n | .and a b, n | .or a b, n
  | .iadd a b, n | .isub a b, n | .imul a b, n | .ult a b, n | .lt a b, n
  | .add64 a b, n | .sub64 a b, n | .mul64 a b, n => uses a n || uses b n
  | .fma a b c, n | .fma64 a b c, n | .ite a b c, n => uses a n || uses b n || uses c n
  | .neg a, n | .abs a, n | .bits a, n | .ofBits a, n | .shl a _, n | .shr a _, n | .zext a, n
  | .trunc a, n | .table _ a, n | .cvt a, n | .ext a, n | .rnd a, n | .bits64 a, n
  | .ofBits64 a, n | .cvt64 a, n | .neg64 a, n => uses a n
  | .let_ e body, n => uses e n || uses body (n + 1)

/-- An expression: the statements to run first, and the C expression. -/
def expr {Γ : List Ty} {t : Ty} : Exp Γ t → List String → M (Array String × String)
  | .var i, ns => do
    let v := ns.getD (Var.idx i) "?"
    modify fun st => { st with used := st.used.insert v }
    return (#[], v)
  | .f32 w, _ => return (#[], ← liftM (m := Except String) (f32Lit w))
  | @Exp.word _ n w, _ => return (#[], ← liftM (m := Except String) (wordLit n w))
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
  | @Exp.xor _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "^" a b)
  | @Exp.and _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "&" a b)
  | @Exp.or _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "|" a b)
  | @Exp.iadd _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "+" a b)
  | @Exp.isub _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "-" a b)
  | @Exp.imul _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "*" a b)
  | @Exp.ult _ n a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, ← binop n "<" a b)
  | @Exp.shl _ n a k, ns => do
    let (s1, a) ← expr a ns
    return (s1, ← shift n "<<" a k)
  | @Exp.shr _ n a k, ns => do
    let (s1, a) ← expr a ns
    return (s1, ← shift n ">>" a k)
  | .zext a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"((uint64_t){a})")
  | .trunc a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"((uint32_t){a})")
  | @Exp.table _ n ws i, ns => do
    let len := ws.length
    if len = 0 ∨ len &&& (len - 1) ≠ 0 then
      throw s!"table of {len} entries: the length must be a power of two"
    let t ← liftM (m := Except String) (tyC (.bv n))
    let lits ← liftM (m := Except String) (ws.mapM (wordLit n))
    let (s1, i) ← expr i ns
    let v ← table t len lits
    return (s1, s!"{v}[{i} & {len - 1}u]")
  | .cvt a, ns => do
    let (s1, a) ← expr a ns
    -- a C99 compound literal reads the same bits as `int64_t` (exact-width: two's complement)
    return (s1, s!"((float)((union \{ uint64_t u; int64_t i; }) \{ .u = {a} }).i)")
  | .lt a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} < {b})")
  | @Exp.ite _ t c a b, ns => do
    let (s1, c) ← expr c ns
    let (s2, a) ← expr a ns
    let (s3, b) ← expr b ns
    if s2.isEmpty && s3.isEmpty then return (s1, s!"({c} ? {a} : {b})")
    -- arms with statements: run only the arm taken
    let v ← fresh
    let ty ← liftM (m := Except String) (tyC t)
    return (s1 ++ #[s!"{ty} {v};", s!"if ({c}) \{"] ++ indent (s2.push s!"{v} = {a};") ++
      #["} else {"] ++ indent (s3.push s!"{v} = {b};") ++ #["}"], v)
  | @Exp.let_ _ s _ e body, ns => do
    if !uses body 0 then return ← expr body ("?" :: ns)
    let v ← fresh
    let (s2, r) ← expr body (v :: ns)
    if !(← get).used.contains v then return (s2, r)
    let (s1, e) ← expr e ns
    let ty ← liftM (m := Except String) (tyC s)
    return ((s1.push s!"const {ty} {v} = {e};") ++ s2, r)

  | .f64 w, _ => return (#[], ← liftM (m := Except String) (f64Lit w))
  | .add64 a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} + {b})")
  | .sub64 a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} - {b})")
  | .mul64 a b, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    return (s1 ++ s2, s!"({a} * {b})")
  | .ext a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"((double){a})")
  | .rnd a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"((float){a})")
  | .bits64 a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"mathri_bits64({a})")
  | .ofBits64 a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"mathri_double({a})")
  | .cvt64 a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"((double)((union \{ uint64_t u; int64_t i; }) \{ .u = {a} }).i)")
  | .fma64 a b c, ns => do
    let (s1, a) ← expr a ns
    let (s2, b) ← expr b ns
    let (s3, c) ← expr c ns
    return (s1 ++ s2 ++ s3, s!"__builtin_fma({a}, {b}, {c})")
  | .neg64 a, ns => do
    let (s1, a) ← expr a ns
    return (s1, s!"(-{a})")

/-- An expression in tail position: statements ending in `return`. -/
def tail {Γ : List Ty} {t : Ty} : Exp Γ t → List String → M (Array String)
  | .ite c a b, ns => do
    let (s1, c) ← expr c ns
    let ta ← tail a ns
    let tb ← tail b ns
    return s1 ++ #[s!"if ({c}) \{"] ++ indent ta ++ #["} else {"] ++ indent tb ++ #["}"]
  | @Exp.let_ _ s _ e body, ns => do
    if !uses body 0 then return ← tail body ("?" :: ns)
    let v ← fresh
    let tb ← tail body (v :: ns)
    if !(← get).used.contains v then return tb
    let (s1, e) ← expr e ns
    let ty ← liftM (m := Except String) (tyC s)
    return (s1.push s!"const {ty} {v} = {e};") ++ tb
  | e, ns => do
    let (s1, r) ← expr e ns
    return s1.push s!"return {r};"

def prelude : String := "#include <stdint.h>
#include <float.h>
#include <limits.h>

#if !defined(FLT_EVAL_METHOD) || FLT_EVAL_METHOD != 0
#error \"mathri: the proofs assume FLT_EVAL_METHOD == 0\"
#endif
#if !defined(__FMA__) && !defined(__ARM_FEATURE_FMA)
#error \"mathri: hardware FMA required (x86: -mfma or -march=x86-64-v3)\"
#endif
#if defined(__FAST_MATH__)
#error \"mathri: -ffast-math invalidates the proofs\"
#endif
#if INT_MAX > 0x7fffffff
#error \"mathri: uint32_t arithmetic must not promote to int\"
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

static inline uint64_t mathri_bits64(double f) {
  union { double f; uint64_t u; } v;
  v.f = f;
  return v.u;
}

static inline double mathri_double(uint64_t u) {
  union { double f; uint64_t u; } v;
  v.u = u;
  return v.f;
}
"

/-- One `float name(float x)` definition. -/
def fn1 (f : Fn1) : Except String String := do
  let (body, st) ← (tail f.body ["x"]).run {}
  let body := st.tabs.map (·.2.2) ++ body
  return s!"float {f.name}(float x) \{\n" ++ "\n".intercalate (indent body).toList ++ "\n}\n"

/-- One `double name(double x)` definition. -/
def fn1d (f : Fn1D) : Except String String := do
  let (body, st) ← (tail f.body ["x"]).run {}
  let body := st.tabs.map (·.2.2) ++ body
  return s!"double {f.name}(double x) \{\n" ++ "\n".intercalate (indent body).toList ++ "\n}\n"

end Mathri.Emit
