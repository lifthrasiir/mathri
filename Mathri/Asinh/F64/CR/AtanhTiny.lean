/-
Tiny inputs of the correctly rounded binary64 `atanh`: for a binary64 `x` with `|x| ≤ 2^-27`,
`artanh x` rounds to `x` itself (`atCR_tiny`), with no axiom.

For `0 ≤ v ≤ 2^-27`, `artanh v - v = v³/3 + v⁵/5 + … ≤ (1/3 + 2^-50)·v/2^54`, below the
`(3/4)·v·2^-54` that `Mathri.Atan.fk_rn_tiny` asks. The bound `2^-26` of `asinh` does not hold
here: just below `2^-26`, `artanh x - x ≈ x³/3` passes half an ulp of `x`.
-/
module

public import Mathri.Atan.F64.CR.FastSpecRound
public import Mathri.Asinh.F64.AtanhCore
public import Mathri.Asinh.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- `0 ≤ artanh v - v ≤ (3/4)·v/2^54` for `0 ≤ v ≤ 2^-27`. -/
private theorem atCR_tiny_pos {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2 ^ 27) :
    0 ≤ Real.artanh v - v ∧ |Real.artanh v - v| ≤ 3 / 4 * (v / 2 ^ 54) := by
  have hv : |v| < 1 := by rw [abs_of_nonneg hv0]; linarith only [hv1]
  have k1 := Real.abs_log_sub_add_sum_range_le hv 3
  have k2 := Real.abs_log_sub_add_sum_range_le (x := -v) (by rwa [abs_neg]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k1 k2
  norm_num at k1 k2
  rw [abs_of_nonneg hv0] at k1 k2
  have hd : v ^ 4 / (1 - v) ≤ 2 * v ^ 4 := by
    rw [div_le_iff₀ (by linarith only [hv1])]
    have := pow_nonneg hv0 4
    nlinarith only [this, hv1, hv0]
  have h2 : v ^ 2 ≤ 1 / 2 ^ 54 := by
    have := pow_le_pow_left₀ hv0 hv1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
    exact this
  have h3 : v ^ 3 ≤ v / 2 ^ 54 := by
    rw [show v ^ 3 = v * v ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left h2 hv0; linarith only [this]
  have h30 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
  have h4 : v ^ 4 ≤ v / 2 ^ 81 := by
    rw [show v ^ 4 = v ^ 3 * v by ring]
    have := mul_le_mul_of_nonneg_left hv1 h30
    have h5 : v ^ 3 * (1 / 2 ^ 27) ≤ v / 2 ^ 54 * (1 / 2 ^ 27) :=
      mul_le_mul_of_nonneg_right h3 (by norm_num)
    have e : v / 2 ^ 54 * (1 / 2 ^ 27) = v / 2 ^ 81 := by ring
    linarith only [this, h5, e]
  have h43 : v ^ 4 ≤ v ^ 3 / 2 ^ 27 := by
    rw [show v ^ 4 = v ^ 3 * v by ring]
    have := mul_le_mul_of_nonneg_left hv1 h30; linarith only [this]
  have hL := artanh_half hv0 (by linarith only [hv1])
  rw [Real.log_div (by linarith only [hv0]) (by linarith only [hv1])] at hL
  obtain ⟨a1, a2⟩ := abs_le.1 k1
  obtain ⟨b1, b2⟩ := abs_le.1 k2
  have l1 : 0 ≤ Real.artanh v - v := by rw [hL]; linarith only [a1, a2, b1, b2, hd, h43, h30]
  have l2 : Real.artanh v - v ≤ v / 2 ^ 54 / 3 + 2 * (v / 2 ^ 81) := by
    rw [hL]; linarith only [a1, a2, b1, b2, hd, h4, h30, h3]
  refine ⟨l1, ?_⟩
  rw [abs_of_nonneg l1]
  have : v / 2 ^ 54 / 3 + 2 * (v / 2 ^ 81) ≤ 3 / 4 * (v / 2 ^ 54) := by
    have : 0 ≤ v * (5 / 12 / 2 ^ 54 - 2 / 2 ^ 81) := mul_nonneg hv0 (by norm_num)
    linarith only [this]
  linarith only [l2, this]

/-- `|artanh x - x| ≤ (3/4)·|x|/2^54` for `|x| ≤ 2^-27`. -/
private theorem atCR_tiny_close {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 27) :
    |Real.artanh x - x| ≤ 3 / 4 * (|x| / 2 ^ 54) := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢; exact (atCR_tiny_pos h0 hx).2
  · rw [abs_of_nonpos h0] at hx ⊢
    have := (atCR_tiny_pos (v := -x) (by linarith only [h0]) hx).2
    rwa [artanh_odd, show -Real.artanh x - -x = -(Real.artanh x - x) by ring, abs_neg] at this

/-- `artanh a ≥ 2^-27` for `2^-27 ≤ a < 1`. -/
theorem atCR_artanh_ge {a : ℝ} (h0 : 1 / 2 ^ 27 ≤ a) (h1 : a < 1) : 1 / 2 ^ 27 ≤ Real.artanh a := by
  have k := (atCR_tiny_pos (v := 1 / 2 ^ 27) (by norm_num) le_rfl).1
  have m := Real.artanh_le_artanh (x := 1 / 2 ^ 27) (by norm_num) h1 h0
  linarith only [k, m]

/-- **Tiny inputs**: `RN(artanh x) = x` for a finite `x` with `|x| ≤ 2^-27`. -/
theorem atCR_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 27) :
    Model.roundAt fmt (Real.artanh (val x)) = val x := by
  by_cases h0 : val x = 0
  · rw [h0, Real.artanh_zero]; exact roundAt_of_onGrid onGrid_zero
  · exact Mathri.Atan.fk_rn_tiny (onGrid_val hx) h0 (atCR_tiny_close h)

end Mathri.Asinh
