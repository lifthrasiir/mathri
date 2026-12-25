/-
The binary64 `atanpi_in` as a Lean model (`atanpi64InF`) and as a MathriIR program
(`atanpi64InIR`), and the program computes the model (`atanpi64InFn_run`).

    |x| < 4·2^-1074            → endsSF(c, bits(-c)), c = ±0 or ±2^-1074 with the sign of x:
                                  [x, x] at ±0, [+0, 2^-1074] and [-2^-1074, -0] above
    4·2^-1074 ≤ |x| < 2^-27    → the accurate path, truncating (`Mathri.Atanpi.atanpiColdIR` with
                                  `z`), then endsSF(c, bits(c))
    |x| = 1                    → [±1/4, ±1/4]
    2^-27 ≤ |x| < 2^54         → `atan_in`'s selection (`Mathri.Atan.arc64InSel`) on the fast pair
                                  of `cr` times `1/π` (`ap64MulZ`) with the sign of x, and the
                                  accurate path; then endsSF(c, e)
    2^54 ≤ |x| < ∞             → [1/2 - 2^-54, 1/2], negated for x < 0
    ±∞                         → [±1/2, ±1/2]
    NaN                        → [NaN, NaN]
-/
module

public import Mathri.Atan.F64.IN.Fn
public import Mathri.Atanpi.F64.CR.Fn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `1/4`. -/
def wQuarter64 : Nat := 0x3fd0000000000000

/-- `1/2 - 2^-54`, the binary64 below `1/2`. -/
def wHalfD64 : Nat := 0x3fdfffffffffffff

/-- The word of `c` below `4·2^-1074`: the sign of `ux` (`ux - ax`), plus `1` unless `ax = 0`. -/
def apTinyW (ux ax : BitVec 64) : BitVec 64 :=
  ux - ax + ((ax + 3#64) >>> 2)

/-! ## The model -/

/-- The main path of `atanpi_in` on `x`, `2^-27 ≤ |x| < 2^54`, `|x| ≠ 1`: `(c, e)`. -/
def atanpi64InMainF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  arc64InSel (arcSgnPair (ap64MulZ fm (a64AtanF fm W (d64 (absW x).toNat))) x) (acc (bits64 x))

/-- `atanpi_in`, around the accurate path `acc` (truncating). -/
def atanpi64InF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then
        if (absW x).toNat < 4 then
          endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
            (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))
        else endsSF (Mathri.Log2.withBits (acc (bits64 x))).1 (Mathri.Log2.withBits (acc (bits64 x))).2
      else if absW x = 0x3ff0000000000000#64 then (a64Sgn (d64 wQuarter64) x, a64Sgn (d64 wQuarter64) x)
      else endsSF (atanpi64InMainF fm W acc x).1 (atanpi64InMainF fm W acc x).2
    else if (absW x).toNat < 0x7ff0000000000000 then
      if (bits64 x).toNat < 2 ^ 63 then (d64 wHalfD64, d64 wHalf64)
      else (d64 0xbfe0000000000000, d64 0xbfdfffffffffffff)
    else (a64Sgn (d64 wHalf64) x, a64Sgn (d64 wHalf64) x)
  else (d64 wNaN64, d64 wNaN64)

/-! ## The program -/

/-- `atanpi_in` with FMA in the fast path (`fm`) or without. -/
def atanpi64InIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "atanpi_in: [lo, hi] around atan(x)/pi.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3e40000000000000#64))
        (.ite (.note (.rem "|x| < 4*2^-1074: ends c (+-0 or +-2^-1074, sign of x) and -c.")
            (.ult (v# 0) (.word 4#64)))
          -- [c, ax, ux, x]
          (.let_ "c" (.ofBits64 (.iadd (.isub (v# 1) (v# 0)) (.shr (.iadd (v# 0) (.word 3#64)) 2)))
            (arcEndsIR (.tcons (v# 0) (.tcons (.bits64 (.neg64 (v# 0))) .tnil))))
          -- [ux, ax, ux, x]
          (.let_ "ux" (v# 1) (arcEndsIR (Mathri.Log2.withBitsIR (acc _)))))
        (.ite (.note (.rem "\n|x| = 1 gives exactly +-1/4.")
            (.eq (v# 0) (.word 0x3ff0000000000000#64)))
          -- [q, ax, ux, x]
          (.let_ "q" (a64SgnIR (.f64 wQuarter64) (v# 1)) (arcPairIR (v# 0) (v# 0)))
          -- [ux, ax, ux, x], then [a, ux, ax, ux, x] for the fast path
          (.let_ "ux" (v# 1) (arcEndsIR (arc64InSelIR acc (sgnPairIR (ap64MulZIR fm
            (.let_ "a"
                (.note
                  (.rem "\nFast path: cr's atan pair times 1/pi with the sign of x, else accurate.")
              (.ofBits64 (v# 1))) (a64AtanFIR fm W)))))))))
      (.ite
          (.note (.rem "\n|x| >= 2^54: atanpi(x) is next to +-1/2; infinities give exactly +-1/2.")
          (.ult (v# 0) (.word 0x7ff0000000000000#64)))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (arcPairIR (.f64 wHalfD64) (.f64 wHalf64))
          (arcPairIR (.f64 0xbfe0000000000000) (.f64 0xbfdfffffffffffff)))
        -- [h, ax, ux, x]
        (.let_ "h" (a64SgnIR (.f64 wHalf64) (v# 1)) (arcPairIR (v# 0) (v# 0)))))
    (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (arcPairIR (v# 0) (v# 0)))))

/-! ## The program computes the model -/

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem atanpi64InIR_eval {fm : Bool} (W : A64CRWords)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : ArcAccIR acc accF) (x : Binary64) :
    (atanpi64InIR fm W acc).evalP a64Pool (.cons x .nil) =
      ((atanpi64InF fm W accF x).1, (atanpi64InF fm W accF x).2, ()) := by
  unfold atanpi64InIR atanpi64InF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]
        by_cases h4 : (absW x).toNat < 4
        · iteT h4; rw [ite_eq_left h4, a64let_eval]
          exact arcEndsIR_eval _ _ rfl
        · iteF h4; rw [ite_eq_right h4, a64let_eval]
          refine arcEndsIR_eval _ _ ?_
          rw [Mathri.Log2.withBitsIR_eval]
          exact congrArg (fun c => ((Mathri.Log2.withBits c).1, (Mathri.Log2.withBits c).2, ()))
            (hacc _ _ _)
      · iteF h3; rw [ite_eq_right h3]
        by_cases h5 : absW x = 0x3ff0000000000000#64
        · iteT h5; rw [ite_eq_left h5, a64let_eval]; rfl
        · iteF h5; rw [ite_eq_right h5, a64let_eval]
          exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _ (sgnPairIR_eval _ x _
            (ap64MulZIR_eval fm _ _
              ((a64let_eval _ _ _ _).trans (a64AtanFIR_eval (fm := fm) _ W _ _)))))
    · iteF h2; rw [ite_eq_right h2]
      by_cases h6 : (absW x).toNat < 0x7ff0000000000000
      · iteT h6; rw [ite_eq_left h6]
        by_cases hs : (bits64 x).toNat < 2 ^ 63
        · iteT hs; rw [ite_eq_left hs]; rfl
        · iteF hs; rw [ite_eq_right hs]; rfl
      · iteF h6; rw [ite_eq_right h6, a64let_eval]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

/-- `atanpi_in` as a function. -/
def atanpi64InFn (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1DI :=
  ⟨name, atanpi64InIR fm W acc⟩

theorem atanpi64InFn_run {fm : Bool} (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (x : Binary64) :
    (atanpi64InFn fm W acc name).run x = atanpi64InF fm W accF x := by
  rw [Fn1DI.run, show (atanpi64InFn fm W acc name).body = atanpi64InIR fm W acc from rfl, Exp.eval,
    atanpi64InIR_eval W hacc x]

end Mathri.Atanpi
