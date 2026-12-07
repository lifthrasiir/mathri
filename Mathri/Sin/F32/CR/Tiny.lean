/-
Tiny inputs of the correctly rounded `sinf`: for a binary32 `x` with `0 < |x| < 2^-12`,
`sin x` rounds to `x` itself, since `|sin x - x| ≤ |x|³/6` is far below the grid spacing at `x`.
-/
import Mathri.F32.EFT

namespace Mathri.Sin

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- Two grid points at or above `2^E`, closer than `2^(E-23)`, are equal. -/
theorem grid_eq_of_close {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (E : ℤ)
    (hEa : (2 : ℝ) ^ E ≤ |a|) (hEb : (2 : ℝ) ^ E ≤ |b|) (hab : |a - b| < 2 ^ (E - 23)) : a = b := by
  obtain ⟨n, rfl⟩ := exists_int_of_le ha E hEa
  obtain ⟨m, rfl⟩ := exists_int_of_le hb E hEb
  have hg := two_zpow_pos (E - 23)
  rw [← sub_mul, abs_mul, abs_of_pos hg] at hab
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    push_cast; exact (mul_lt_iff_lt_one_left hg).1 hab
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  have : n = m := by rw [abs_lt] at h2; omega
  rw [this]

/-- `roundAt (sin x) = x` for a grid point `0 < |x| < 2^-12`. -/
theorem roundAt_sin_tiny {x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 4096) :
    Model.roundAt fmt (Real.sin x) = x := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  -- `|sin x - x| ≤ |x|³/5`
  have hs : |Real.sin x - x| ≤ |x| ^ 3 / 5 := by
    have h := Real.sin_bound (x := x) (by linarith)
    have e : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6 := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h6 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    rw [h6]
    have h4 : |x| ^ 5 / 100 ≤ |x| ^ 3 / 30 := by
      have : |x| ^ 5 = |x| ^ 3 * |x| ^ 2 := by ring
      rw [this]
      have : 0 ≤ |x| ^ 3 := by positivity
      have : |x| ^ 2 ≤ 1 := by
        have : |x| ≤ 1 := by linarith
        nlinarith [abs_nonneg x]
      nlinarith
    linarith
  -- the rounding moves at most as far
  have hr := round_nearest hg (Real.sin x)
  have hd : |Model.roundAt fmt (Real.sin x) - x| ≤ 2 * (|x| ^ 3 / 5) := by
    have e : Model.roundAt fmt (Real.sin x) - x =
        (Model.roundAt fmt (Real.sin x) - Real.sin x) + (Real.sin x - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm x] at hr
    linarith
  -- `|x|³·(2/3) < 2^(E-24)` since `|x|² < 2^-24` and `|x| < 2^(E+1)`
  have hgE := two_zpow_pos E
  have hE24 : (2 : ℝ) ^ (E - 24) = 2 ^ E / 2 ^ 24 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  have hE23 : (2 : ℝ) ^ (E - 1 - 23) = 2 ^ E / 2 ^ 24 := by
    rw [show E - 1 - 23 = E - 24 by ring, hE24]
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  have hx2 : |x| ^ 2 < 1 / 2 ^ 24 := by
    have : |x| ^ 2 < (1 / 4096) ^ 2 := by
      exact pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
    linarith [show ((1 : ℝ) / 4096) ^ 2 = 1 / 2 ^ 24 by norm_num]
  have hsmall : 2 * (|x| ^ 3 / 5) < 2 ^ E / 2 ^ 24 := by
    have h3 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
    rw [hE1'] at hE2
    have : |x| * |x| ^ 2 < (2 * 2 ^ E) * (1 / 2 ^ 24) :=
      mul_lt_mul'' hE2 hx2 (abs_nonneg _) (by positivity)
    rw [h3]
    have : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 24) = 2 * (2 ^ E / 2 ^ 24) := by ring
    nlinarith
  have hpos : (0 : ℝ) < 2 ^ E / 2 ^ 24 := by positivity
  apply grid_eq_of_close (onGrid_roundAt _) hg (E - 1)
  · -- `|roundAt (sin x)| ≥ |x| - small ≥ 2^(E-1)`
    have : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    rw [this]
    have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt (Real.sin x))
    rw [abs_sub_comm] at this
    have : (2 : ℝ) ^ E / 2 ^ 24 ≤ 2 ^ E / 2 :=
      div_le_div_of_nonneg_left hgE.le (by norm_num) (by norm_num)
    linarith
  · have : (2 : ℝ) ^ (E - 1) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · rw [hE23]; linarith

end Mathri.Sin
