/-
The interval versions of the binary32 powers, `powf_in`, `pownf_in` and `powrf_in`, as MathriIR
programs and their Lean models.

The core is that of the correctly rounded programs (`Mathri.Pow.pwMag`) with the tail `pwTailIn`,
which returns the ends of `X^y` (`X = |x|`) as one word (`Mathri.Pow.InN`):

    |y| ≤ 0x1.715476p-32   → X = 1: [1, 1]; else [1, 1⁺] when X^y > 1, [1⁻, 1] when X^y < 1
    E < 2^-149·(1 - 2^-30)   → [0, 2^-149]
    E ≥ 2^128 - 2^103       → [largest finite, +∞]
    the gate passes (`pwGate`) → [c⁻, c] or [c, c⁺] by the sign of `E - c`, `c = RN32(E)`
    otherwise              → the truncating accurate path (`powf_in_accurate`)

and the core's `+0` and `+∞` mean `[0, 2^-149]` and `[largest finite, +∞]`. The shells are those
of `powf`, `pownf` and `powrf` with both ends: a word `m` gives `lo = min(m mod 2^31, 0x7f7fffff)`
and `hi = lo + 1 - ⌊m/2^31⌋` (`decLo`, `decHi`), negated and swapped for a negative result, and
the special values of Annex F at both ends.
-/
module

public import Mathri.Pow.F32.CR.Fn
public import Mathri.Pow.F32.P0.Fn
public import Mathri.Pow.F32.IN.Gate
public import Mathri.Pow.F32.IN.LinAcc
public import Mathri.F32.EndsEx

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf Ends32 endsW m63)
open Mathri.Log2 (L64AccData)
open Mathri.Exp2 (A64Data)

/-- One more than the word of `0x1.715476p-32`, as a binary64. -/
def wY1 : BitVec 64 := 0x3df7154760000001#64

/-- `2^-149·(1 - 2^-30)` and `2^128 - 2^103`. -/
def wLo : Nat := 0x369fffffff800000
def wOvf : Nat := 0x47effffff0000000

/-- The ends near `1`, for `|y| ≤ 0x1.715476p-32`. -/
def nearOne (ax : BitVec 32) (yd : Binary64) : BitVec 32 :=
  if decide (ax = 0x3f800000#32) then 0xbf800000#32
  else if decide ((if decide ((0x3f800000#32).toNat < ax.toNat) then 1#32 else 0#32) =
      (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd)).toNat <
        (0x8000000000000000#64).toNat) then 1#32 else 0#32)) then 0x3f800000#32
  else 0x3f7fffff#32

/-- The lower end's word from the gate: the word of `c = RN32(E)`, less one when `E < c`. -/
def gateLo (e : Binary64) : BitVec 32 :=
  wordOf (rndF e) -
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e - extF (rndF e))) >>> 63).setWidth 32

/-- **The tail of `powf_in`** (the accurate path as its program computes it). `y = 1` gives
`[|x|, |x|]` first: the gate cannot pass on an exact result, and `pownf(x, 1)` is common. -/
def pwTailIn (DL : L64AccData) (DE : A64Data) (e yd : Binary64) (ax : BitVec 32) : BitVec 32 :=
  if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) = 0x3ff0000000000000#64) then
    ax ||| 0x80000000#32
  else if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) &&& m63).toNat < wY1.toNat) then
    nearOne ax yd
  else if decide (e < f64w wLo) then 0#32
  else if decide (e < f64w wOvf) then
    (if pwGate e then gateLo e
      else (pfAccInIR DL DE [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (pfEnv ax yd))
  else 0x7f800000#32

/-- The tail of `powf_in`, in the context `[E, yd, ax, …]`. -/
def pwTailInIR (DL : L64AccData) (DE : A64Data) {Γ : List Ty} : Exp (PwTailCtx Γ) .u32 :=
  .note (.rem "Ends of |x|^y in one word m: lower |m|, upper the next float unless bit 31 set.") <|
  .note (.rem "y = 1: both ends are |x| (an exact result would not pass the gate).") <|
  .ite (.eq (.bits64 (v# 1)) (.word 0x3ff0000000000000#64)) (.or (v# 2) (.word 0x80000000#32))
  (.note (.rem "|y| <= 0x1.715476p-32: |x|^y is within one float of 1, on the side given") <|
   .note (.rem "by whether |x| > 1 and the sign of y.") <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word m63)) (.word wY1))
    (.ite (.eq (v# 2) (.word 0x3f800000#32)) (.word 0xbf800000#32)
      (.ite (.eq (.ite (.ult (.word 0x3f800000#32) (v# 2)) (.word 1#32) (.word 0#32))
          (.ite (.ult (.bits64 (v# 1)) (.word 0x8000000000000000#64)) (.word 1#32) (.word 0#32)))
        (.word 0x3f800000#32) (.word 0x3f7fffff#32)))
    (.note (.rem "E below 2^-149: the ends are 0 and 2^-149.") <|
    .ite (.lt64 (v# 0) (.f64 wLo)) (.word 0#32)
      (.ite (.lt64 (v# 0) (.f64 wOvf))
        (.note (.rem "If E is more than 2^-39*E away from c = RN32(E), the ends are c and its") <|
         .note (.rem "neighbour toward E; else use the accurate (truncating) path.") <|
        .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word m63)) (.word k39))
            (.and (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) (.word m63)))
          (.isub (.bits (.rnd (v# 0))) (.trunc (.shr (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) 63)))
          (pfAccInCall DL DE (.bits64 (.ext (.ofBits (v# 2)))) (.bits64 (v# 1))))
        (.word 0x7f800000#32))))

theorem pwTailIn_ok (DL : L64AccData) (DE : A64Data) :
    PwTailOK (fun w => ExecFloat.Binary.ofNatBits w) (pwTailInIR DL DE) (pwTailIn DL DE) := by
  intro Γ' e yd ax ρ
  rfl

/-! ## The ends of a word -/

/-- The lower end of a word: its magnitude, at most the largest finite. -/
def decLo (m : BitVec 32) : BitVec 32 :=
  if decide ((m &&& 0x7fffffff#32).toNat < (0x7f7fffff#32).toNat) then m &&& 0x7fffffff#32
  else 0x7f7fffff#32

/-- The upper end: the next word, or the same when bit 31 is set. -/
def decHi (m : BitVec 32) : BitVec 32 := decLo m + 1#32 - (m >>> 31)

/-- Both ends of one value. -/
def dupE (z : Binary32) : Ends32 := (z, z, ())

/-- The ends from the magnitude word `m`, negated and swapped for `neg`. -/
def magE (m : BitVec 32) (neg : Bool) : Ends32 :=
  if neg then (ofW32 (decHi m ||| 0x80000000#32), ofW32 (decLo m ||| 0x80000000#32), ())
  else (ofW32 (decLo m), ofW32 (decHi m), ())

/-- `dupE` as a program. -/
def dupIR {Γ : List Ty} (e : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .let_ "z" e (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- `magE` as a program, on the word `m` and the sign `neg` (in the context after `m`). -/
def magIR {Γ : List Ty} (m : Exp Γ .u32) (neg : Exp (.u32 :: Γ) .bool) : Exp Γ (.tup [.f32, .f32]) :=
  -- [m, …]; [neg, m, …]; [a, neg, m, …]
  .note (.rem "Both ends from the word m: lo = min(|m|, max float), hi = lo + 1 - (bit 31 of m)") <|
  .note (.rem "(so hi = lo if bit 31 says exact); both negated and swapped if neg.") <|
  .let_ "m" m (.let_ "neg" neg (.let_ "a" (.and (v# 1) (.word 0x7fffffff#32))
  -- lo: [lo, a, neg, m, …]; hi: [hi, lo, a, neg, m, …]
  (.let_ "lo" (.ite (.ult (v# 0) (.word 0x7f7fffff#32)) (v# 0) (.word 0x7f7fffff#32))
  (.let_ "hi" (.isub (.iadd (v# 0) (.word 1#32)) (.shr (v# 3) 31))
    (.ite (v# 3)
      (.tcons (.ofBits (.or (v# 0) (.word 0x80000000#32)))
        (.tcons (.ofBits (.or (v# 1) (.word 0x80000000#32))) .tnil))
      (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil)))))))

theorem magIR_eval {Γ : List Ty} (m : Exp Γ .u32) (neg : Exp (.u32 :: Γ) .bool) (ρ : Env Γ) :
    (magIR m neg).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magE (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (neg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ)) := by
  simp only [magIR, magE, decHi, decLo, Exp.evalP, Env.get]

/-- `magE m false` as a program, on the word `m` (positive fast path, no sign branch). -/
def magPosIR {Γ : List Ty} (m : Exp Γ .u32) : Exp Γ (.tup [.f32, .f32]) :=
  -- [m, …]; [a, m, …]; [lo, a, m, …]; [hi, lo, a, m, …]
  .let_ "m" m (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  (.let_ "lo" (.ite (.ult (v# 0) (.word 0x7f7fffff#32)) (v# 0) (.word 0x7f7fffff#32))
  (.let_ "hi" (.isub (.iadd (v# 0) (.word 1#32)) (.shr (v# 2) 31))
    (.tcons (.ofBits (v# 1)) (.tcons (.ofBits (v# 0)) .tnil)))))

theorem magPosIR_eval {Γ : List Ty} (m : Exp Γ .u32) (ρ : Env Γ) :
    (magPosIR m).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magE (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) false := by
  simp only [magPosIR, magE, decHi, decLo, Exp.evalP, Env.get, Bool.false_eq_true, ite_false]

/-! ## The shells -/

/-- `powf_in(x, y)` around the core `mag ax yd`, as its program computes it. -/
def powfGIW (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Ends32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if decide (ay.toNat < (1#32).toNat) then dupE (ofW32 0x3f800000#32)
  else if decide (ux = 0x3f800000#32) then dupE (ofW32 0x3f800000#32)
  else if decide ((0x7f800000#32).toNat < ax.toNat) then dupE (ofW32 0x7fc00000#32)
  else if decide ((0x7f800000#32).toNat < ay.toNat) then dupE (ofW32 0x7fc00000#32)
  else
    let yneg := decide ((0x7fffffff#32).toNat < uy.toNat)
    let xneg := decide ((0x7fffffff#32).toNat < ux.toNat)
    let fy := decide (ay.toNat < (0x7f800000#32).toNat)
    -- `y` finite and an odd integer
    let yo := if fy then yOddW ay else fy
    if decide (ax.toNat < (1#32).toNat) then
      (if yneg then (if yo then dupE (ofW32 ((ux &&& 0x80000000#32) ||| 0x7f800000#32)) else dupE (ofW32 0x7f800000#32))
        else (if yo then dupE x else dupE (ofW32 0#32)))
    else if decide (ax = 0x7f800000#32) then
      (if (if xneg then yo else xneg) then (if yneg then dupE (ofW32 0x80000000#32) else dupE (ofW32 0xff800000#32))
        else (if yneg then dupE (ofW32 0#32) else dupE (ofW32 0x7f800000#32)))
    else if fy then
      (if (if xneg then yNotIntW ay else xneg) then
        dupE (ofW32 0x7fc00000#32)
        else magE (mag ax (extF y)) (if xneg then yo else xneg))
    else if decide (ax = 0x3f800000#32) then dupE (ofW32 0x3f800000#32)
    else if decide ((if decide (ax.toNat < (0x3f800000#32).toNat) then 1#32 else 0#32) =
        (if yneg then 1#32 else 0#32)) then dupE (ofW32 0x7f800000#32)
    else dupE (ofW32 0#32)

/-- `pownf_in(x, n)`, as its program computes it. -/
def pownfGIW (mag : BitVec 32 → Binary64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if decide (n = 0#64) then dupE (ofW32 0x3f800000#32)
  else if decide ((0x7f800000#32).toNat < ax.toNat) then dupE (ofW32 0x7fc00000#32)
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x80000000#32
    if decide (ax.toNat < (1#32).toNat) then
      (if nneg then (if odd then dupE (ofW32 (sx ||| 0x7f800000#32)) else dupE (ofW32 0x7f800000#32))
        else (if odd then dupE x else dupE (ofW32 0#32)))
    else if decide (ax = 0x7f800000#32) then
      (if nneg then (if odd then dupE (ofW32 sx) else dupE (ofW32 0#32))
        else (if odd then dupE x else dupE (ofW32 0x7f800000#32)))
    else magE (mag ax (cvt64F n)) (if odd then decide (sx = 0x80000000#32) else odd)

/-- `powrf_in(x, y)`, as its program computes it. -/
def powrfGIW (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Ends32 :=
  let ux := wordOf x
  let uy := wordOf y
  let ax := ux &&& 0x7fffffff#32
  let ay := uy &&& 0x7fffffff#32
  if decide ((0x7f800000#32).toNat < ax.toNat) then dupE (ofW32 0x7fc00000#32)
  else if decide ((0x7f800000#32).toNat < ay.toNat) then dupE (ofW32 0x7fc00000#32)
  else if decide ((0x80000000#32).toNat < ux.toNat) then dupE (ofW32 0x7fc00000#32)
  else
    let yneg := decide ((0x7fffffff#32).toNat < uy.toNat)
    let yz := decide (ay.toNat < (1#32).toNat)
    if decide (ax.toNat < (1#32).toNat) then
      (if yz then dupE (ofW32 0x7fc00000#32) else if yneg then dupE (ofW32 0x7f800000#32) else dupE (ofW32 0#32))
    else if decide (ax = 0x7f800000#32) then
      (if yz then dupE (ofW32 0x7fc00000#32) else if yneg then dupE (ofW32 0#32) else dupE (ofW32 0x7f800000#32))
    else if yz then dupE (ofW32 0x3f800000#32)
    else if decide (ay.toNat < (0x7f800000#32).toNat) then
      (if decide (ax = 0x3f800000#32) then dupE (ofW32 0x3f800000#32) else magE (mag ax (extF y)) false)
    else if decide (ax = 0x3f800000#32) then dupE (ofW32 0x7fc00000#32)
    else if decide ((if decide (ax.toNat < (0x3f800000#32).toNat) then 1#32 else 0#32) =
        (if yneg then 1#32 else 0#32)) then dupE (ofW32 0x7f800000#32)
    else dupE (ofW32 0#32)

/-! ## The programs -/

/-- `powf_in`, in the context `[y, x]` of `Mathri.IR.Fn2I`. -/
def powfIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "powf_in: ends enclosing x^y; special cases of C23 Annex F on the bits first.") <|
  -- ux: [y, x]; uy: [ux, y, x]; ax: [uy, ux, y, x]; ay: [ax, uy, ux, y, x]
  .let_ "ux" (.bits (v# 1))
  (.let_ "uy" (.bits (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "y = +-0 or x = +1 give 1, even for a NaN; then NaN arguments give NaN.") <|
  .ite (.ult (v# 0) (.word 1#32)) (dupIR (.ofBits (.word 0x3f800000#32)))
  (.ite (.eq (v# 3) (.word 0x3f800000#32)) (dupIR (.ofBits (.word 0x3f800000#32)))
  (.ite (.ult (.word 0x7f800000#32) (v# 1)) (dupIR (.ofBits (.word 0x7fc00000#32)))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (dupIR (.ofBits (.word 0x7fc00000#32)))
  -- yneg: [ay, ax, uy, ux, y, x]
  (.note (.rem "\nSigns of y and x, y finite, and y an odd integer.") <|
  .let_ "yneg" (.ult (.word 0x7fffffff#32) (v# 2))
  -- xneg: [yneg, ay, ax, uy, ux, y, x]
  (.let_ "xneg" (.ult (.word 0x7fffffff#32) (v# 4))
  -- fy: [xneg, yneg, ay, ax, uy, ux, y, x]
  (.let_ "fy" (.ult (v# 2) (.word 0x7f800000#32))
  -- yo: [fy, xneg, yneg, ay, ax, uy, ux, y, x]
  (.let_ "yo" (.ite (v# 0) (yOddIR (v# 3)) (v# 0))
  -- [yo, fy, xneg, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "x = +-0: infinity for y < 0, else zero; signed like x if y is an odd integer.") <|
  .ite (.ult (v# 5) (.word 1#32))
    -- divide-by-zero for finite `y` only: `pow(±0, -∞) = +∞` raises nothing
    (.ite (v# 3)
      (.ite (v# 0)
        (.flag .divByZero (v# 9) (dupIR (.ofBits (.or (.and (v# 7) (.word 0x80000000#32)) (.word 0x7f800000#32)))))
        (.ite (v# 1) (.flag .divByZero (v# 9) (dupIR (.ofBits (.word 0x7f800000#32))))
          (dupIR (.ofBits (.word 0x7f800000#32)))))
      (.ite (v# 0) (dupIR (v# 9)) (dupIR (.ofBits (.word 0#32)))))
  (.note (.rem "x = +-infinity: zero or infinity by the sign of y; negative for x < 0, y odd.") <|
  .ite (.eq (v# 5) (.word 0x7f800000#32))
    (.ite (.ite (v# 2) (v# 0) (v# 2))
      (.ite (v# 3) (dupIR (.ofBits (.word 0x80000000#32))) (dupIR (.ofBits (.word 0xff800000#32))))
      (.ite (v# 3) (dupIR (.ofBits (.word 0#32))) (dupIR (.ofBits (.word 0x7f800000#32)))))
  (.note (.rem "Finite y: NaN for x < 0 and non-integer y; else the ends of |x|^y, signed.") <|
  .ite (v# 1)
    (.ite (.ite (v# 2) (yNotIntIR (v# 4)) (v# 2))
      (.flag .invalid (v# 9) (dupIR (.ofBits (.word 0x7fc00000#32))))
      (magIR (mag (v# 5) (.ext (v# 8))) (.ite (v# 3) (v# 1) (v# 3))))
  (.note (.rem "y = +-infinity: 1 for |x| = 1; infinity if |x| < 1 matches y < 0, else zero.") <|
  .ite (.eq (v# 5) (.word 0x3f800000#32)) (dupIR (.ofBits (.word 0x3f800000#32)))
  (.ite (.eq (.ite (.ult (v# 5) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))
      (.ite (v# 3) (.word 1#32) (.word 0#32)))
    (dupIR (.ofBits (.word 0x7f800000#32))) (dupIR (.ofBits (.word 0#32)))))))))))))))))))

/-- `pownf_in`, in the context `[n, x]`. -/
def pownfIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "pownf_in: ends enclosing x^n; special cases of C23 Annex F first.") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [ax, ux, n, x]
  (.note (.rem "n = 0 gives 1, even for a NaN x; then a NaN x gives NaN.") <|
  .ite (.eq (v# 2) (.word 0#64)) (dupIR (.ofBits (.word 0x3f800000#32)))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (dupIR (.ofBits (.word 0x7fc00000#32)))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x80000000#32))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "x = +-0: infinity for n < 0, else zero; signed like x if n is odd.") <|
  .ite (.ult (v# 3) (.word 1#32))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (dupIR (.ofBits (.or (v# 0) (.word 0x7f800000#32)))) (dupIR (.ofBits (.word 0x7f800000#32)))))
      (.ite (v# 1) (dupIR (v# 6)) (dupIR (.ofBits (.word 0#32)))))
  (.note (.rem "x = +-infinity: zero for n < 0, else infinity; signed like x if n is odd.") <|
  .ite (.eq (v# 3) (.word 0x7f800000#32))
    (.ite (v# 2)
      (.ite (v# 1) (dupIR (.ofBits (v# 0))) (dupIR (.ofBits (.word 0#32))))
      (.ite (v# 1) (dupIR (v# 6)) (dupIR (.ofBits (.word 0x7f800000#32)))))
  (.note (.rem "Finite nonzero x: the ends of |x|^n, negated for x < 0 and odd n.") <|
  magIR (mag (v# 3) (.cvt64 (v# 5))) (.ite (v# 2) (.eq (v# 1) (.word 0x80000000#32)) (v# 2)))))))))))

/-- `powrf_in`, in the context `[y, x]`. -/
def powrfIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "powrf_in: ends enclosing x^y, x >= 0 only; special cases of Annex F first.") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "uy" (.bits (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "NaN arguments give NaN; so does x < 0 (not -0), raising invalid.") <|
  .ite (.ult (.word 0x7f800000#32) (v# 1)) (dupIR (.ofBits (.word 0x7fc00000#32)))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (dupIR (.ofBits (.word 0x7fc00000#32)))
  (.ite (.ult (.word 0x80000000#32) (v# 3)) (.flag .invalid (v# 5) (dupIR (.ofBits (.word 0x7fc00000#32))))
  -- yneg: [ay, ax, uy, ux, y, x]; yz: [yneg, …]
  (.let_ "yneg" (.ult (.word 0x7fffffff#32) (v# 2))
  (.let_ "yz" (.ult (v# 1) (.word 1#32))
  -- [yz, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "x = +-0: NaN if y = +-0, +infinity if y < 0, else +0.") <|
  .ite (.ult (v# 3) (.word 1#32))
    (.ite (v# 0) (.flag .invalid (v# 7) (dupIR (.ofBits (.word 0x7fc00000#32))))
      (.ite (v# 1)
        -- divide-by-zero for finite `y` only: `powr(±0, -∞) = +∞` raises nothing
        (.ite (.ult (v# 2) (.word 0x7f800000#32)) (.flag .divByZero (v# 7) (dupIR (.ofBits (.word 0x7f800000#32))))
          (dupIR (.ofBits (.word 0x7f800000#32))))
        (dupIR (.ofBits (.word 0#32)))))
  (.note (.rem "x = +infinity: NaN if y = +-0, +0 if y < 0, else +infinity.") <|
  .ite (.eq (v# 3) (.word 0x7f800000#32))
    (.ite (v# 0) (.flag .invalid (v# 7) (dupIR (.ofBits (.word 0x7fc00000#32))))
      (.ite (v# 1) (dupIR (.ofBits (.word 0#32))) (dupIR (.ofBits (.word 0x7f800000#32)))))
  (.note (.rem "y = +-0 gives 1.") <|
  .ite (v# 0) (dupIR (.ofBits (.word 0x3f800000#32)))
  (.note (.rem "Finite y: 1 for x = 1, else the ends of x^y.") <|
  .ite (.ult (v# 2) (.word 0x7f800000#32))
    (.ite (.eq (v# 3) (.word 0x3f800000#32)) (dupIR (.ofBits (.word 0x3f800000#32)))
      (magIR (mag (v# 3) (.ext (v# 6))) (.bconst false)))
  (.note (.rem "y = +-infinity: NaN for x = 1; infinity if x < 1 matches y < 0, else zero.") <|
  .ite (.eq (v# 3) (.word 0x3f800000#32)) (.flag .invalid (v# 7) (dupIR (.ofBits (.word 0x7fc00000#32))))
  (.ite (.eq (.ite (.ult (v# 3) (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))
      (.ite (v# 1) (.word 1#32) (.word 0#32)))
    (dupIR (.ofBits (.word 0x7f800000#32))) (dupIR (.ofBits (.word 0#32)))))))))))))))))

/-! ## The programs compute the models -/

private theorem yNotIntIR_evalI {Γ : List Ty} (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yNotIntIR ay).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      yNotIntW (ay.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [yNotIntIR, yNotIntW, yShift, Exp.evalP, Env.get]
  rfl

private theorem yOddIR_evalI {Γ : List Ty} (ay : Exp Γ .u32) (ρ : Env Γ) :
    (yOddIR ay).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      yOddW (ay.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [yOddIR, yOddW, yFracZeroIR, yFracZero, yShift, Exp.evalP, Env.get]
  rfl

theorem powfIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powfGIW magF x y := by
  simp only [powfIRI, dupIR, Exp.evalP, Env.get, hm, magIR_eval, yOddIR_evalI, yNotIntIR_evalI, ite_self]
  simp only [powfGIW, dupE, wordOf, ofW32, extF]

theorem pownfIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (pownfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownfGIW magF x n := by
  simp only [pownfIRI, dupIR, Exp.evalP, Env.get, hm, magIR_eval]
  rfl

theorem powrfIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powrfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrfGIW magF x y := by
  simp only [powrfIRI, dupIR, Exp.evalP, Env.get, hm, magIR_eval, ite_self]
  rfl

/-! ## Fast-path wrappers -/

/-- `powf_in` with the positive finite fast path. -/
def powfQGIW (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Ends32 :=
  if pqFastW (wordOf x) (wordOf y &&& 0x7fffffff#32) then magE (mag (wordOf x) (extF y)) false
  else powfGIW mag x y

/-- `pownf_in` with the positive finite fast path. -/
def pownfQGIW (mag : BitVec 32 → Binary64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  if pqFastNW (wordOf x) then
    magE (if decide (n = 0#64) then 0xbf800000#32 else mag (wordOf x) (cvt64F n)) false
  else pownfGIW mag x n

/-- `powrf_in` with the positive finite fast path. -/
def powrfQGIW (mag : BitVec 32 → Binary64 → BitVec 32) (x y : Binary32) : Ends32 :=
  if pqFastW (wordOf x) (wordOf y &&& 0x7fffffff#32) then magE (mag (wordOf x) (extF y)) false
  else powrfGIW mag x y

def powfQIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (pqFastIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
    (.note (.rem "Fast path: x positive, finite, not 1; y finite, nonzero.") <|
      magPosIR (mag (.bits (v# 1)) (.ext (v# 0))))
    (.call (ps := [.f32, .f32]) (params := ["x", "y"]) "powf_in_slow" .cold (powfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

def pownfQIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  .ite (pqFastNIR (.bits (v# 1)))
    (.note (.rem "Fast path: x positive and finite; n = 0 gives [1, 1] by a select.") <|
      magPosIR (.ite (.eq (v# 0) (.word 0#64)) (.word 0xbf800000#32) (mag (.bits (v# 1)) (.cvt64 (v# 0)))))
    (.call (ps := [.f32, .u64]) (params := ["x", "n"]) "pownf_in_slow" .cold (pownfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

def powrfQIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (pqFastIR (.bits (v# 1)) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
    (magPosIR (mag (.bits (v# 1)) (.ext (v# 0))))
    (.call (ps := [.f32, .f32]) (params := ["x", "y"]) "powrf_in_slow" .cold (powrfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem powfQIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powfQIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powfQGIW magF x y := by
  have h := powfIRI_eval hm x y
  have hc : (Exp.call (ps := [.f32, .f32]) (params := ["x", "y"]) "powf_in_slow" .cold
      (powfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  unfold powfQIRI
  rw [Exp.evalP, hc, h]
  simp only [pqFastIR, magPosIR_eval, Exp.evalP, Env.get, hm]
  rfl

theorem pownfQIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (pownfQIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownfQGIW magF x n := by
  have h := pownfIRI_eval hm x n
  have hc : (Exp.call (ps := [.f32, .u64]) (params := ["x", "n"]) "pownf_in_slow" .cold
      (pownfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := rfl
  unfold pownfQIRI
  rw [Exp.evalP, hc, h]
  simp only [pqFastNIR, magPosIR_eval, Exp.evalP, Env.get, hm]
  rfl

theorem powrfQIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x y : Binary32) :
    (powrfQIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrfQGIW magF x y := by
  have h := powrfIRI_eval hm x y
  have hc : (Exp.call (ps := [.f32, .f32]) (params := ["x", "y"]) "powrf_in_slow" .cold
      (powrfIRI mag)
      (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := rfl
  unfold powrfQIRI
  rw [Exp.evalP, hc, h]
  simp only [pqFastIR, magPosIR_eval, Exp.evalP, Env.get, hm]
  rfl

private theorem and_lowI {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x7fffffff#32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem and_signI {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x80000000#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
    Nat.testBit_lt_two_pow (by omega)]
  rfl

theorem powfQGIW_eq (mag : BitVec 32 → Binary64 → BitVec 32) : powfQGIW mag = powfGIW mag := by
  funext x y
  unfold powfQGIW
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4, h5⟩ := pqFastW_bits h
    have hA := and_lowI h2
    have hs : ¬ (0x7fffffff#32).toNat < (wordOf x).toNat := by show ¬ 2147483647 < _; omega
    unfold powfGIW
    have e1 : ¬ (wordOf y &&& 0x7fffffff#32).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e3 : ¬ (0x7f800000#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : (wordOf y &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by show _ < 2139095040; omega
    simp only [hA, e1, e2, e3, e4, e5, e6, hs, h5, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true]
  · rfl

theorem pownfQGIW_eq (mag : BitVec 32 → Binary64 → BitVec 32) : pownfQGIW mag = pownfGIW mag := by
  funext x n
  unfold pownfQGIW
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := pqFastNW_bits h
    by_cases h3 : n = 0#64
    · unfold pownfGIW
      simp only [h3, decide_true, ite_true, magE, decHi, decLo, dupE, Bool.false_eq_true, ite_false]
      rfl
    have hA := and_lowI h2
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : wordOf x &&& 0x80000000#32 = 0#32 := and_signI h2
    have e7 : (0#32 : BitVec 32) ≠ 0x80000000#32 := by decide
    unfold pownfGIW
    simp only [hA, e2, e4, e5, e6, e7, h3, decide_false, Bool.false_eq_true, ite_false]
    cases decide (n &&& 1#64 = 1#64) <;> rfl
  · rfl

theorem powrfQGIW_eq (mag : BitVec 32 → Binary64 → BitVec 32) : powrfQGIW mag = powrfGIW mag := by
  funext x y
  unfold powrfQGIW
  split
  · rename_i h
    obtain ⟨h1, h2, h3, h4, h5⟩ := pqFastW_bits h
    have hA := and_lowI h2
    have e1 : ¬ (wordOf y &&& 0x7fffffff#32).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e3 : ¬ (0x7f800000#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : (wordOf y &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by show _ < 2139095040; omega
    have e7 : ¬ (0x80000000#32).toNat < (wordOf x).toNat := by show ¬ 2147483648 < _; omega
    unfold powrfGIW
    simp only [hA, e1, e2, e3, e4, e5, e6, e7, h5, decide_false, decide_true, Bool.false_eq_true,
      ite_false, ite_true]
  · rfl

end Mathri.Pow
