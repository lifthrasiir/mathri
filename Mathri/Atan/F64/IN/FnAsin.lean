/-
The binary64 `asin_in` as a MathriIR program, and its Lean model.

    |x| < 2^-26                → endsSF(x, bits(x)): [x, x⁺] for x > 0, [x⁻, x] for x < 0
                                  (away from zero; [x, x] at ±0, where the step bits are zero)
    2^-26 ≤ |x| < 1            → the main path, then endsSF(c, e)
    x = ±1                     → [RN(π/2), its successor], negated for x = -1
    otherwise                  → [NaN, NaN]

The main path is that of `atan_in` (`Mathri.Atan.F64.IN.FnAtan`) on the fast path of `cr`'s `asin`
(`Mathri.Atan.a64AsinFIR`), and the accurate path `Mathri.Atan.asinAccIn`.
-/
module

public import Mathri.Atan.F64.IN.Fn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The main path of `asin_in` on `x`, `2^-26 ≤ |x| < 1`: `(c, e)`. -/
def asin64InMainF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  arc64InSel (arcSgnPair (a64AsinF fm W (d64 (absW x).toNat)) x) (acc (bits64 x))

/-- `asin_in`, around the accurate path `acc`. -/
def asin64InF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then endsSF x (bits64 x)
    else endsSF (asin64InMainF fm W acc x).1 (asin64InMainF fm W acc x).2
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then (d64 wPI2h, d64 wPI2hU) else (d64 wNPI2hU, d64 wNPI2h)
  else (d64 wNaN64, d64 wNaN64)

/-- `asin_in` with FMA in the fast path (`fm`) or without. -/
def asin64InIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "asin_in: the interval [lo, hi] of binary64 around asin x.") <|
              .note (.rem "ux: the bits of x; ax: those of |x|.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.note (.rem "|x| < 2^-26: asin x is just beyond x, away from zero, so the ends are x") <|
       .note (.rem "and its neighbour ([x, x] when x = 0).") <|
        (.ult (v# 0) (.word 0x3e50000000000000#64)))
      (arcEndsIR (.tcons (v# 2) (.tcons (v# 1) .tnil)))
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x] for the fast path
      (.let_ "ux" (v# 1)
        (arcEndsIR (arc64InSelIR acc (sgnPairIR (.let_ "a"
          (.note (.rem "\nMain path: the fast path of asin on a = |x| gives a double-double") <|
           .note (.rem "around asin |x|; its words take the sign of x; then the rounding test,") <|
           .note (.rem "and the two ends from its result.")
              (.ofBits64 (v# 1)))
          (a64AsinFIR fm W)))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.note (.rem "\n|x| = 1: asin x = +-pi/2, between +-RN(pi/2) and the next binary64") <|
             .note (.rem "away from zero.")
          (.ult (v# 1) (.word 0x8000000000000000#64))) (arcPairIR (.f64 wPI2h) (.f64 wPI2hU))
        (arcPairIR (.f64 wNPI2hU) (.f64 wNPI2h)))
      (.let_ "nan" (.note (.rem "\n|x| > 1 or NaN: both ends are NaN.")
          (.ofBits64 (.word 0x7ff8000000000000#64)))
        (arcPairIR (v# 0) (v# 0))))))

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem asin64InIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (x : Binary64) :
    (asin64InIR fm W acc).evalP a64Pool (.cons x .nil) =
      ((asin64InF fm W accF x).1, (asin64InF fm W accF x).2, ()) := by
  unfold asin64InIR asin64InF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]
      exact arcEndsIR_eval _ _ rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _ (sgnPairIR_eval _ x _
        ((a64let_eval _ _ _ _).trans (a64AsinFIR_eval (fm := fm) _ W _ _))))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

/-- `asin_in` as a function. -/
def asin64InFn (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1DI :=
  ⟨name, asin64InIR fm W acc⟩

theorem asin64InFn_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (x : Binary64) :
    (asin64InFn fm W acc name).run x = asin64InF fm W accF x := by
  rw [Fn1DI.run, show (asin64InFn fm W acc name).body = asin64InIR fm W acc from rfl, Exp.eval,
    asin64InIR_eval W hacc x]

end Mathri.Atan
