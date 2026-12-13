/-
Tiny inputs of the correctly rounded binary64 `asinh`: for a binary64 `x` with `|x| < 2^-26`,
`asinh x` rounds to `x` itself (`asCR_tiny`), with no axiom.

With `b = asinh |x| ≤ |x|`, `|x| - b = sinh b - b ≤ 0.17·b³ ≤ (2/3)·|x|·2^-54`, below the
`(3/4)·|x|·2^-54` that `Mathri.Atan.fk_rn_tiny` asks (the spacing below a power of two is half the
one above).
-/
module

public import Mathri.Atan.F64.CR.FastSpecRound
public import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- `|asinh x - x| ≤ (3/4)·|x|/2^54` for `|x| ≤ 2^-26`. -/
private theorem asinh_tiny_close {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 26) :
    |Real.arsinh x - x| ≤ 3 / 4 * (|x| / 2 ^ 54) := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 ^ 26 → |Real.arsinh v - v| ≤ 3 / 4 * (v / 2 ^ 54) := by
    intro v hv0 hv1
    set b := Real.arsinh v with hbd
    have hb0 : 0 ≤ b := Real.arsinh_nonneg_iff.2 hv0
    have hsb : Real.sinh b = v := Real.sinh_arsinh v
    have hbv : b ≤ v := by rw [← hsb]; exact Real.self_le_sinh_iff.2 hb0
    have hb1 : b ≤ 1 / 2 ^ 26 := hbv.trans hv1
    have k := Mathri.Real.sinh_taylor9 hb0 (hb1.trans (by norm_num))
    rw [hsb] at k
    have hb2 : b ^ 2 ≤ 1 / 2 ^ 52 := by
      have := pow_le_pow_left₀ hb0 hb1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
      exact this
    have p3 : b ^ 3 ≤ b / 2 ^ 52 := by
      rw [show b ^ 3 = b * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb0; linarith only [this]
    have hb3 : 0 ≤ b ^ 3 := by positivity
    have p5 : b ^ 5 ≤ b ^ 3 := by
      rw [show b ^ 5 = b ^ 3 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb3; linarith only [this, hb3]
    have hb5 : 0 ≤ b ^ 5 := by positivity
    have p7 : b ^ 7 ≤ b ^ 5 := by
      rw [show b ^ 7 = b ^ 5 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb5; linarith only [this, hb5]
    have hb7 : 0 ≤ b ^ 7 := by positivity
    have p9 : b ^ 9 ≤ b ^ 7 := by
      rw [show b ^ 9 = b ^ 7 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb7; linarith only [this, hb7]
    have hb9 : 0 ≤ b ^ 9 := by positivity
    have p11 : b ^ 11 ≤ b ^ 9 := by
      rw [show b ^ 11 = b ^ 9 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb9; linarith only [this, hb9]
    have hvb : v - b ≤ 3 / 4 * (b / 2 ^ 54) := by
      have := (abs_le.1 k).2; linarith only [this, p3, p5, p7, p9, p11, hb3]
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hbv])]
    have : 3 / 4 * (b / 2 ^ 54) ≤ 3 / 4 * (v / 2 ^ 54) := by linarith only [hbv]
    linarith only [hvb, this]
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢; exact key x h0 hx
  · rw [abs_of_nonpos h0] at hx ⊢
    have := key (-x) (by linarith only [h0]) hx
    rwa [Real.arsinh_neg, show -Real.arsinh x - -x = -(Real.arsinh x - x) by ring, abs_neg] at this

/-- **Tiny inputs**: `RN(asinh x) = x` for a finite `x` with `|x| ≤ 2^-26`. -/
theorem asCR_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 26) :
    Model.roundAt fmt (Real.arsinh (val x)) = val x := by
  by_cases h0 : val x = 0
  · rw [h0, Real.arsinh_zero]; exact roundAt_of_onGrid onGrid_zero
  · exact Mathri.Atan.fk_rn_tiny (onGrid_val hx) h0 (asinh_tiny_close h)

end Mathri.Asinh
