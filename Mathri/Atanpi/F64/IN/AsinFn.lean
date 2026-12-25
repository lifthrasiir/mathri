/-
The binary64 `asinpi_in` and `acospi_in` as Lean models (`asinpi64InF`, `acospi64InF`) and as
MathriIR programs, and the programs compute the models.

`asinpi_in`:

    |x| < 4·2^-1074            → endsSF(c, bits(-c)), c = ±0 or ±2^-1074 with the sign of x
    4·2^-1074 ≤ |x| < 2^-26    → the truncating accurate path (`asinpiColdIR` with `z`), then
                                  endsSF(c, bits(c))
    2^-26 ≤ |x| < 1            → `atan_in`'s selection (`Mathri.Atan.arc64InSel`) on `asin`'s fast
                                  pair times `1/π` with the sign of x, and the accurate path
    |x| = 1                    → [±1/2, ±1/2]
    otherwise                  → [NaN, NaN]

`acospi_in`:

    x = ±0                     → [1/2, 1/2]
    0 < x < 2^-55              → [1/2 - 2^-54, 1/2]
    -2^-55 < x < 0             → [1/2, 1/2 + 2^-53]
    2^-55 ≤ |x| < 1            → the selection on `acos`'s fast pair times `1/π`, and the truncating
                                  accurate path (`acospiColdIR` with `z`)
    1, -1                      → [+0, +0], [1, 1]
    otherwise                  → [NaN, NaN]
-/
module

public import Mathri.Atan.F64.IN.Fn
public import Mathri.Atanpi.F64.CR.AsinFn
public import Mathri.Atanpi.F64.IN.Fn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `1/2 + 2^-53`, the binary64 above `1/2`. -/
def wHalfU64 : Nat := 0x3fe0000000000001

/-! ## The models -/

/-- The main path of `asinpi_in`, `2^-26 ≤ |x| < 1`: `(c, e)`. -/
def asinpi64InMainF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  arc64InSel (arcSgnPair (ap64MulZ fm (sqAsinCRF fm (d64 (absW x).toNat))) x) (acc (bits64 x))

/-- `asinpi_in`, around the truncating accurate path `acc`. -/
def asinpi64InF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then
      if (absW x).toNat < 4 then
        endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
          (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))
      else endsSF (Mathri.Log2.withBits (acc (bits64 x))).1 (Mathri.Log2.withBits (acc (bits64 x))).2
    else endsSF (asinpi64InMainF fm acc x).1 (asinpi64InMainF fm acc x).2
  else if (absW x).toNat < wOne64 + 1 then (a64Sgn (d64 wHalf64) x, a64Sgn (d64 wHalf64) x)
  else (d64 wNaN64, d64 wNaN64)

/-- The main path of `acospi_in`, `2^-55 ≤ |x| < 1`: `(c, e)`. -/
def acospi64InMainF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  arc64InSel (ap64MulZ fm (sqAcosCRF fm (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))))
    (acc (bits64 x))

/-- `acospi_in`, around the truncating accurate path `acc`. -/
def acospi64InF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then
      if absW x = 0#64 then (d64 wHalf64, d64 wHalf64)
      else if (bits64 x).toNat < 2 ^ 63 then (d64 wHalfD64, d64 wHalf64) else (d64 wHalf64, d64 wHalfU64)
    else endsSF (acospi64InMainF fm acc x).1 (acospi64InMainF fm acc x).2
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then (d64 wZero64, d64 wZero64) else (d64 wOne64, d64 wOne64)
  else (d64 wNaN64, d64 wNaN64)

/-! ## The programs -/

/-- `asinpi_in` with FMA in the fast path (`fm`) or without. -/
def asinpi64InIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "asinpi_in: [lo, hi] around asin(x)/pi.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64))
      (.ite (.note (.rem "|x| < 4*2^-1074: the ends are c (+-0 or +-2^-1074, sign of x) and -c.")
          (.ult (v# 0) (.word 4#64)))
        -- [c, ax, ux, x]
        (.let_ "c" (.ofBits64 (.iadd (.isub (v# 1) (v# 0)) (.shr (.iadd (v# 0) (.word 3#64)) 2)))
          (arcEndsIR (.tcons (v# 0) (.tcons (.bits64 (.neg64 (v# 0))) .tnil))))
        -- [ux, ax, ux, x]
        (.let_ "ux" (v# 1) (arcEndsIR (Mathri.Log2.withBitsIR (acc _)))))
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x] for the fast path
      (.let_ "ux" (v# 1) (arcEndsIR (arc64InSelIR acc (sgnPairIR (ap64MulZIR fm
        (.let_ "a"
            (.note (.rem "\nFast path: asin(|x|)/pi with the sign of x, else the accurate path.")
          (.ofBits64 (v# 1))) (sqAsinCRIR fm))))))))
    (.ite (.note (.rem "\n|x| = 1: [+-1/2, +-1/2]. |x| > 1 and NaN: [NaN, NaN].")
        (.ult (v# 0) (.word 0x3ff0000000000001#64)))
      -- [h, ax, ux, x]
      (.let_ "h" (a64SgnIR (.f64 wHalf64) (v# 1)) (arcPairIR (v# 0) (v# 0)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (arcPairIR (v# 0) (v# 0))))))

/-- `acospi_in` with FMA in the fast path (`fm`) or without. -/
def acospi64InIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "acospi_in: [lo, hi] around acos(x)/pi.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.note (.rem "|x| < 2^-55: acos(x)/pi is next to 1/2; x = 0 gives [1/2, 1/2].")
        (.ult (v# 0) (.word 0x3c80000000000000#64)))
      (.ite (.eq (v# 0) (.word 0#64))
        (arcPairIR (.f64 wHalf64) (.f64 wHalf64))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (arcPairIR (.f64 wHalfD64) (.f64 wHalf64))
          (arcPairIR (.f64 wHalf64) (.f64 wHalfU64))))
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x] for the fast path
      (.let_ "ux" (v# 1) (arcEndsIR (arc64InSelIR acc (ap64MulZIR fm
        (.let_ "a" (.note (.rem "\nFast path: acos(x)/pi, else the accurate path.")
            (.ofBits64 (v# 1)))
          (sqAcosCRIR fm)))))))
    (.ite (.note (.rem "\nx = 1 gives 0, x = -1 gives 1; |x| > 1 and NaN give NaN.")
        (.ult (v# 0) (.word 0x3ff0000000000001#64)))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (arcPairIR (.f64 wZero64) (.f64 wZero64))
        (arcPairIR (.f64 wOne64) (.f64 wOne64)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (arcPairIR (v# 0) (v# 0))))))

/-! ## The programs compute the models -/

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem asinpi64InIR_eval {fm : Bool}
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : ArcAccIR acc accF) (x : Binary64) :
    (asinpi64InIR fm acc).evalP a64Pool (.cons x .nil) =
      ((asinpi64InF fm accF x).1, (asinpi64InF fm accF x).2, ()) := by
  unfold asinpi64InIR asinpi64InF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]
      by_cases h4 : (absW x).toNat < 4
      · iteT h4; rw [ite_eq_left h4, a64let_eval]
        exact arcEndsIR_eval _ _ rfl
      · iteF h4; rw [ite_eq_right h4, a64let_eval]
        refine arcEndsIR_eval _ _ ?_
        rw [Mathri.Log2.withBitsIR_eval]
        exact congrArg (fun c => ((Mathri.Log2.withBits c).1, (Mathri.Log2.withBits c).2, ()))
          (hacc _ _ _)
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _ (sgnPairIR_eval _ x _
        (ap64MulZIR_eval fm _ _ ((a64let_eval _ _ _ _).trans (sqAsinCRIR_eval fm _ _)))))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2, a64let_eval]; rfl
    · iteF h2; rw [ite_eq_right h2, a64let_eval]; rfl

private theorem acospi64InIR_eval {fm : Bool}
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : ArcAccIR acc accF) (x : Binary64) :
    (acospi64InIR fm acc).evalP a64Pool (.cons x .nil) =
      ((acospi64InF fm accF x).1, (acospi64InF fm accF x).2, ()) := by
  unfold acospi64InIR acospi64InF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]
      by_cases h0 : absW x = 0#64
      · iteT h0; rw [ite_eq_left h0]; rfl
      · iteF h0; rw [ite_eq_right h0]
        by_cases hs : (bits64 x).toNat < 2 ^ 63
        · iteT hs; rw [ite_eq_left hs]; rfl
        · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _
        (ap64MulZIR_eval fm _ _ ((a64let_eval _ _ _ _).trans (sqAcosCRIR_eval fm _ _ _))))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2, a64let_eval]; rfl

/-- `asinpi_in` as a function. -/
def asinpi64InFn (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, asinpi64InIR fm acc⟩

/-- `acospi_in` as a function. -/
def acospi64InFn (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, acospi64InIR fm acc⟩

theorem asinpi64InFn_run {fm : Bool} {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (x : Binary64) :
    (asinpi64InFn fm acc name).run x = asinpi64InF fm accF x := by
  rw [Fn1DI.run, show (asinpi64InFn fm acc name).body = asinpi64InIR fm acc from rfl, Exp.eval,
    asinpi64InIR_eval hacc x]

theorem acospi64InFn_run {fm : Bool} {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (x : Binary64) :
    (acospi64InFn fm acc name).run x = acospi64InF fm accF x := by
  rw [Fn1DI.run, show (acospi64InFn fm acc name).body = acospi64InIR fm acc from rfl, Exp.eval,
    acospi64InIR_eval hacc x]

end Mathri.Atanpi
