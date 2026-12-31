/-
The binary64 `asinh`, `acosh` and `atanh` in the caller's rounding mode with a rounding test
(`asmCrFn`, `acmCrFn`, `atmCrFn`): NaN, or the result rounded in the mode. With `th + tl` the
double-double of the `_pN` programs of every mode (`Mathri.Asinh.asmT`, `acmT`, `atmT`), each is a
logarithm, on the kernel of `log_cr` (`Mathri.Log.lcrEnd`):

    u = th,    d = tl/th                        x ≥ 0
    u = 1/th,  d = -((u·th - 1) + u·tl)         x < 0: log(1/T) = -log T
    log(u + u·d)

Past `2^25`, `th = 2|x|` and `tl = ±1/th`. Below `2^-8`, `asinh` and `atanh` are `x + l` with `l`
the odd polynomial, and the test on `x + l` with a width of `|x³|·2^-48`.
-/
module

public import Mathri.Log.F64.AnyMode.CrFn
public import Mathri.Promise.AltDir64
public import Mathri.Asinh.F64.AnyMode.AsinhFn
public import Mathri.Asinh.F64.AnyMode.AcoshFn
public import Mathri.Asinh.F64.AnyMode.AtanhFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats

/-- The word of `2^-8`. -/
def wCraSmall : BitVec 64 := 0x3f70000000000000#64
/-- The word of `2^25`. -/
def wCraMid : BitVec 64 := 0x4180000000000000#64
/-- The word of `2^1021`. -/
def wCraHuge : BitVec 64 := 0x7fc0000000000000#64
/-- The word of `2^501`. -/
def wCraCut : BitVec 64 := 0x5f40000000000000#64
/-- The sign bit. -/
def wCraSign : BitVec 64 := 0x8000000000000000#64
/-- The word of `2^-48`. -/
def wCraWid : Nat := 0x3cf0000000000000
/-- The word of `1/2`. -/
def wCraHalf : Nat := 0x3fe0000000000000

/-- The coefficients of `(asinh x - x)/x³` and `(atanh x - x)/x³` in `x²`, lowest first. -/
structure CraPoly where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat

/-- `-1/6, 3/40, -5/112, 35/1152`. -/
def craAsinhP : CraPoly :=
  ⟨0xbfc5555555555555, 0x3fb3333333333333, 0xbfa6db6db6db6db7, 0x3f9f1c71c71c71c7⟩

/-- `1/3, 1/5, 1/7, 1/9`. -/
def craAtanhP : CraPoly :=
  ⟨0x3fd5555555555555, 0x3fc999999999999a, 0x3fc2492492492492, 0x3fbc71c71c71c71c⟩

/-! ## The Lean model -/

/-- `u`: `th`, or `1/th` for a negative argument. -/
noncomputable def craU (m : Mode) (neg : Bool) (th : Binary64) : Binary64 :=
  if neg then ExecFloat.Binary.div (d64 wOne64) th m else th

/-- `d`: `tl/th`, or `-((u·th - 1) + u·tl)`. -/
noncomputable def craD (m : Mode) (neg : Bool) (th tl : Binary64) : Binary64 :=
  if neg then
    ExecFloat.Binary.sub
      (ExecFloat.Binary.fma (-(craU m neg th)) th (d64 wOne64) m)
      (ExecFloat.Binary.mul (craU m neg th) tl m) m
  else ExecFloat.Binary.div tl th m

/-- `log(th + tl)`, negated if `neg`, with the rounding test. -/
noncomputable def craLn (m : Mode) (P : LFWords) (cE : Nat) (neg : Bool) (th tl : Binary64) :
    Binary64 :=
  let u := craU m neg th
  let v := lcrV m P u
  lcrEnd m P cE v (lcrS m P u) v (ExecFloat.Binary.add (lcrLo m P u) (craD m neg th tl) m)

/-- `1/th` past `2^25`, or `0` once it is too small to matter (and `d` would underflow). -/
noncomputable def craInv (m : Mode) (th : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)).toNat < wCraCut.toNat then
    ExecFloat.Binary.div (d64 wOne64) th m
  else d64 0

/-- The odd arm below `2^-8`. -/
noncomputable def craOdd (m : Mode) (C : CraPoly) (x : Binary64) : Binary64 :=
  let v2 := ExecFloat.Binary.mul x x m
  let x3 := ExecFloat.Binary.mul x v2 m
  let p := ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v2 (d64 C.c3) (d64 C.c2) m) (d64 C.c1) m)
    (d64 C.c0) m
  lcrTest m x (ExecFloat.Binary.mul x3 p m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x3) &&& 0x7fffffffffffffff#64).toNat)
      (d64 wCraWid) m)

/-- `asinh` with the test, for `2^-40 ≤ |x| < 2^1021`. -/
noncomputable def asmCrF (m : Mode) (P : LFWords) (cE : Nat) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let neg := decide (¬ux.toNat < wCraSign.toNat)
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  if ax.toNat < wCraSmall.toNat then craOdd m craAsinhP x
  else if ax.toNat < wCraMid.toNat then craLn m P cE neg (asmT m a).1 (asmT m a).2
  else
    let th := ExecFloat.Binary.add a a m
    craLn m P cE neg th (craInv m th)

/-- `acosh` with the test, for `1 + 2^-16 ≤ |x| < 2^1021`. -/
noncomputable def acmCrF (m : Mode) (P : LFWords) (cE : Nat) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if ux.toNat < wCraMid.toNat then craLn m P cE false (acmT m x).1 (acmT m x).2
  else if ux.toNat < wCraSign.toNat then
    let th := ExecFloat.Binary.add x x m
    craLn m P cE false th (-(craInv m th))
  else altNaN64

/-- `atanh` with the test, for `2^-40 ≤ |x| < 1`. -/
noncomputable def atmCrF (m : Mode) (P : LFWords) (cE : Nat) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let neg := decide (¬ux.toNat < wCraSign.toNat)
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  if ax.toNat < wCraSmall.toNat then craOdd m craAtanhP x
  else ExecFloat.Binary.mul (craLn m P cE neg (atmT m a).1 (atmT m a).2) (d64 wCraHalf) m

/-! ## The programs -/

/-- `craLn` on `[th, tl, w]`, `w` a word whose sign bit is `neg`. -/
def craLnIR (P : LFWords) (cE : Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "\nlog(u + u*d): u = th and d = tl/th, or u = 1/th with the sign of log(T) \
      changed") <|
  .let_ "u" (.ite (.ult (v# 2) (.word wCraSign)) (v# 0) (.div64 (.f64 wOne64) (v# 0)))
  -- [u, th, tl, w]
  (.let_ "d" (.ite (.ult (v# 3) (.word wCraSign)) (.div64 (v# 2) (v# 1))
      (.sub64 (.fma64 (.neg64 (v# 0)) (v# 1) (.f64 wOne64)) (.mul64 (v# 0) (v# 2))))
  -- [d, u, th, tl, w]
  (.let_ "u'" (v# 1)
  (lfFrontIR P
    -- [lo, s, kf, v, iw, kk, uu, ix, u', d, …]
    (.let_ "a" (.add64 (v# 0) (v# 9))
    -- [a, lo, s, kf, v, …]
    (.let_ "v" (v# 4) (.let_ "s" (v# 3) (.let_ "t'" (v# 1) (.let_ "a'" (v# 3)
      (lcrEndIR P cE)))))))))

theorem craLnIR_evalM (P : LFWords) (cE : Nat) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (th tl : Binary64) (w : BitVec 64) (ρ : Env Γ) :
    (craLnIR P cE).evalM m pool (.cons th (.cons tl (.cons w ρ))) =
      craLn m P cE (decide (¬w.toNat < wCraSign.toNat)) th tl := by
  unfold craLnIR craLn craD craU
  by_cases h : w.toNat < wCraSign.toNat <;>
    simp only [Exp.evalM, Env.get, h, decide_true, decide_false, not_true, not_false_eq_true,
      Bool.false_eq_true, ↓reduceIte, lcrFront_evalM, lcrEndIR_evalM, d64]

/-- The odd arm on `x`. -/
def craOddIR (C : CraPoly) : Exp [.f64] .f64 :=
  .note (.rem "\n|x| < 2^-8: x + x^3*p(x^2), rounding test with a width of |x^3|*2^-48") <|
  .let_ "v2" (.mul64 (v# 0) (v# 0))
  -- [v2, x]
  (.let_ "x3" (.mul64 (v# 1) (v# 0))
  -- [x3, v2, x]
  (.let_ "l" (.mul64 (v# 0) (.fma64 (v# 1)
      (.fma64 (v# 1) (.fma64 (v# 1) (.f64 C.c3) (.f64 C.c2)) (.f64 C.c1)) (.f64 C.c0)))
  -- [l, x3, v2, x]
  (.let_ "e" (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
      (.f64 wCraWid))
  -- [e, l, x3, v2, x]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64))))))))

theorem craOddIR_evalM (C : CraPoly) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (craOddIR C).evalM m pool (.cons x .nil) = craOdd m C x := by
  unfold craOddIR craOdd lcrTest
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- `craInv` of `th`, the first variable. -/
def craInvIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.bits64 (v# 0)) (.word wCraCut)) (.div64 (.f64 wOne64) (v# 0)) (.f64 0)

/-- `asinh`. -/
def asmCrIR (P : LFWords) (cE : Nat)
    (odd : Exp [.f64] .f64 := craOddIR craAsinhP) : Exp [.f64] .f64 :=
  .note (.rem "For 2^-1020 <= |x| < 2^1021, in the current rounding mode.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wCraSmall))
    odd
    (.let_ "ux" (.bits64 (v# 0))
    -- [a, ux, x]
    (.let_ "a" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64)))
      (.ite (.ult (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.word wCraMid))
        -- [th, tl, a, ux, x]
        (.unpack (names := ["tl", "th"]) (asinhTIR false)
          (.let_ "w" (.bits64 (v# 4)) (.let_ "tl'" (v# 2) (.let_ "th'" (v# 2) (craLnIR P cE)))))
        -- [th, a, ux, x]
        (.note (.rem "a + sqrt(1 + a^2) = 2a + 1/(2a) up to a^-3") <|
         .let_ "th" (.add64 (v# 0) (v# 0))
          (.let_ "w" (v# 2) (.let_ "tl" (.let_ "t" (v# 1) craInvIR)
            (.let_ "th'" (v# 2) (craLnIR P cE))))))))

/-- `acosh`. -/
def acmCrIR (P : LFWords) (cE : Nat) : Exp [.f64] .f64 :=
  .note (.rem "For 1 + 2^-16 <= |x| < 2^1021, in the current rounding mode.") <|
  .ite (.ult (.bits64 (v# 0)) (.word wCraMid))
    -- [th, tl, x]
    (.unpack (names := ["tl", "th"]) (acoshTIR false)
      (.let_ "w" (.word 0#64) (.let_ "tl'" (v# 2) (.let_ "th'" (v# 2) (craLnIR P cE)))))
    (.ite (.ult (.bits64 (v# 0)) (.word wCraSign))
      (.note (.rem "x + sqrt(x^2 - 1) = 2x - 1/(2x) up to x^-3") <|
       .let_ "th" (.add64 (v# 0) (v# 0))
        (.let_ "w" (.word 0#64) (.let_ "tl" (.neg64 (.let_ "t" (v# 1) craInvIR))
          (.let_ "th'" (v# 2) (craLnIR P cE)))))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- `atanh`. -/
def atmCrIR (P : LFWords) (cE : Nat)
    (odd : Exp [.f64] .f64 := craOddIR craAtanhP) : Exp [.f64] .f64 :=
  .note (.rem "For 2^-1020 <= |x| < 1, in the current rounding mode.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wCraSmall))
    odd
    (.let_ "ux" (.bits64 (v# 0))
    -- [a, ux, x]
    (.let_ "a" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64)))
      (.mul64
        (.unpack (names := ["ql", "q"]) (atanhTIR false)
          (.let_ "w" (.bits64 (v# 4)) (.let_ "tl'" (v# 2) (.let_ "th'" (v# 2) (craLnIR P cE)))))
        (.f64 wCraHalf))))

/-- The programs, named `name`. -/
def asmCrFn (P : LFWords) (cE : Nat) (name : String) : Fn1D := ⟨name, asmCrIR P cE⟩

def acmCrFn (P : LFWords) (cE : Nat) (name : String) : Fn1D := ⟨name, acmCrIR P cE⟩

def atmCrFn (P : LFWords) (cE : Nat) (name : String) : Fn1D := ⟨name, atmCrIR P cE⟩

end Mathri.Asinh
