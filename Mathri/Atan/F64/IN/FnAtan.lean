/-
The binary64 `atan_in` as a MathriIR program, and its Lean model.

    |x| < 2^-27                → endsSF(x, bits(-x)): [x⁻, x] for x > 0, [x, x⁺] for x < 0
                                  (toward zero; [x, x] at ±0, where the step bits are zero)
    2^-27 ≤ |x| < 2^54         → the main path, then endsSF(c, e)
    |x| ≥ 2^54 and ±∞          → [RN(π/2), its successor], negated for x < 0
    NaN                        → [NaN, NaN]

The main path is `acos_in`'s (`Mathri.Atan.arc64InSel`) on the fast path of `cr`
(`Mathri.Atan.a64AtanFIR`) on `|x|` with the sign of `x` on both words (`arcSgnPair`), and the
accurate path on bits(x), which truncates the signed value (`Mathri.Atan.atanAccIn`).
-/
module

public import Mathri.Atan.F64.IN.Fn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The main path of `atan_in` on `x`, `2^-27 ≤ |x| < 2^54`: `(c, e)`. -/
def atan64InMainF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  arc64InSel (arcSgnPair (a64AtanF fm W (d64 (absW x).toNat)) x) (acc (bits64 x))

/-- `atan_in`, around the accurate path `acc`. -/
def atan64InF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then endsSF x (bits64 (-x))
      else endsSF (atan64InMainF fm W acc x).1 (atan64InMainF fm W acc x).2
    else if (bits64 x).toNat < 2 ^ 63 then (d64 wPI2h, d64 wPI2hU) else (d64 wNPI2hU, d64 wNPI2h)
  else (d64 wNaN64, d64 wNaN64)

/-- `atan_in` with FMA in the fast path (`fm`) or without. -/
def atan64InIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "atan_in: the interval [lo, hi] of binary64 around atan x.") <|
              .note (.rem "ux: the bits of x; ax: those of |x|.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.note (.rem "|x| < 2^-27: atan x is just inside x, toward zero, so the ends are x") <|
         .note (.rem "and its neighbour in that direction.") <|
          (.ult (v# 0) (.word 0x3e40000000000000#64)))
        (arcEndsIR (.tcons (v# 2) (.tcons (.bits64 (.neg64 (v# 2))) .tnil)))
        -- [ux, ax, ux, x], then [a, ux, ax, ux, x] for the fast path
        (.let_ "ux" (v# 1)
          (arcEndsIR (arc64InSelIR acc (sgnPairIR (.let_ "a"
          (.note (.rem "\nMain path: the fast path of atan on a = |x| gives a double-double") <|
           .note (.rem "around atan |x|; its words take the sign of x; then the rounding test,") <|
           .note (.rem "and the two ends from its result.")
              (.ofBits64 (v# 1)))
          (a64AtanFIR fm W)))))))
      (.ite (.note (.rem "\n|x| >= 2^54, infinities included: atan x is between +-RN(pi/2) and") <|
             .note (.rem "the next binary64 away from zero.")
          (.ult (v# 1) (.word 0x8000000000000000#64))) (arcPairIR (.f64 wPI2h) (.f64 wPI2hU))
        (arcPairIR (.f64 wNPI2hU) (.f64 wNPI2h))))
    (.let_ "nan" (.note (.rem "\nNaN: both ends are NaN.")
          (.ofBits64 (.word 0x7ff8000000000000#64)))
        (arcPairIR (v# 0) (v# 0)))))

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem atan64InIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (x : Binary64) :
    (atan64InIR fm W acc).evalP a64Pool (.cons x .nil) =
      ((atan64InF fm W accF x).1, (atan64InF fm W accF x).2, ()) := by
  unfold atan64InIR atan64InF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]
        exact arcEndsIR_eval _ _ rfl
      · iteF h3; rw [ite_eq_right h3, a64let_eval]
        exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _ (sgnPairIR_eval _ x _
          ((a64let_eval _ _ _ _).trans (a64AtanFIR_eval (fm := fm) _ W _ _))))
    · iteF h2; rw [ite_eq_right h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

/-- `atan_in` as a function. -/
def atan64InFn (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1DI :=
  ⟨name, atan64InIR fm W acc⟩

theorem atan64InFn_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (x : Binary64) :
    (atan64InFn fm W acc name).run x = atan64InF fm W accF x := by
  rw [Fn1DI.run, show (atan64InFn fm W acc name).body = atan64InIR fm W acc from rfl, Exp.eval,
    atan64InIR_eval W hacc x]

end Mathri.Atan
