/-
The binary64 `asinpi` and `acospi` as Lean models (`asp64F`, `acp64F`) and as MathriIR programs
(`asp64IR`, `acp64IR`), and the proofs that the programs compute the models.

On `a = |x|` the fast path of the binary64 `asin_cr` and `acos_cr` on the square-root reduction
(`Mathri.Atan.sqAsinCRF`, `sqAcosCRF`) gives `H + L` within `37·2^-69` relative of `arcsin a` or
`arccos x`; the product by `1/π = IPh + IPl` (`ap64MulS`) keeps a double-double, and the result
is `RN(p + s)`, with the sign of `x` for `asinpi`:

* `asinpi`: `|x| < 2^-26` gives `RN(x / RN(π))`, `±1` give `±1/2`;
* `acospi`: `|x| < 2^-55` gives `1/2`, `1` gives `+0` and `-1` gives `1`.

Inputs off `[-1, 1]` give NaN, raising invalid (`Flag`) as Annex F asks of a finite input.
-/
module

public import Mathri.Atanpi.F64.MulS
public import Mathri.Atan.F64.CR.SqFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats

/-- The model of `asinpi`. -/
def asp64F (fm : Bool) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x / d64 wPIh
    else a64Sgn (a64Sum (ap64MulS fm (sqAsinCRF fm (d64 (absW x).toNat)))) x
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wHalf64) x
  else d64 wNaN64

/-- The model of `acospi`. -/
def acp64F (fm : Bool) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wHalf64
    else a64Sum (ap64MulS fm (sqAcosCRF fm (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))))
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wOne64
  else d64 wNaN64

/-! ## The programs -/

/-- `asinpi`. -/
def asp64IR (fm : Bool) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "asin(x)/pi") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64))
      (.note (.rem "|x| < 2^-26: x / RN(pi)") (.div64 (v# 2) (.f64 wPIh)))
      (.note (.rem "2^-26 <= |x| < 1: double-double asin(|x|), times 1/pi, with the sign of x.") <|
      a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) (a64SumIR (ap64MulSIR fm (sqAsinCRIR fm)))) (v# 1)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wHalf64) (v# 1))
      (.note (.rem "Outside [-1, 1], or NaN: NaN, with invalid.")
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-- `acospi`. -/
def acp64IR (fm : Bool) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "acos(x)/pi; below |x| = 2^-55 it rounds to 1/2.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (.f64 wHalf64)
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
      (.let_ "ux" (v# 1) (.let_ "a" (.note
          (.rem "Double-double acos(x), times 1/pi.")
          (.ofBits64 (v# 1))) (a64SumIR (ap64MulSIR fm (sqAcosCRIR fm))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wOne64))
      (.note (.rem "Outside [-1, 1], or NaN: NaN, with invalid.")
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-! ## The programs compute the models -/

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem asp64IR_run (fm : Bool) (name : String) : (⟨name, asp64IR fm⟩ : Fn1D).run = asp64F fm := by
  funext x
  unfold Fn1D.run Exp.eval asp64IR asp64F
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3]
      change ExecFloat.Binary.ofNatBits (bits64 ((a64SumIR (ap64MulSIR fm (sqAsinCRIR fm))).evalP
        a64Pool (.cons _ _)) ^^^ _).toNat = _
      rw [a64SumIR_eval a64Pool _ _ (ap64MulSIR_eval a64Pool fm _ _ (sqAsinCRIR_eval fm _ _))]; rfl
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

theorem acp64IR_run (fm : Bool) (name : String) : (⟨name, acp64IR fm⟩ : Fn1D).run = acp64F fm := by
  funext x
  unfold Fn1D.run Exp.eval acp64IR acp64F
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval, a64let_eval]
      exact a64SumIR_eval a64Pool _ _ (ap64MulSIR_eval a64Pool fm _ _ (sqAcosCRIR_eval fm _ _ _))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

end Mathri.Atanpi
