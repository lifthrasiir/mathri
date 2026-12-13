/-
Tiny inputs of the correctly rounded binary64 `sin`: for a binary64 `x` with `0 < |x| < 2^-26`,
`sin x` rounds to `x` itself.

`|sin x - x| < |x|³/4`, so `RN(sin x)` is within `|x|³/2` of `x`. In the binade `[2^E, 2^(E+1))`
of `|x|` that is below the spacing `2^(E-52)`, and `RN(sin x)` stays in the binade unless `|x| = 2^E`,
where the spacing below, `2^(E-53)`, still exceeds `|x|³/2 = 2^(3E)/2`.
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- Two grid points at or above `2^E`, closer than `2^(E-52)`, are equal. -/
theorem grid_eq_of_close64 {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (E : ℤ)
    (hEa : (2 : ℝ) ^ E ≤ |a|) (hEb : (2 : ℝ) ^ E ≤ |b|) (hab : |a - b| < 2 ^ (E - 52)) : a = b := by
  obtain ⟨n, rfl⟩ := exists_int_of_le ha E hEa
  obtain ⟨m, rfl⟩ := exists_int_of_le hb E hEb
  have hg : (0 : ℝ) < 2 ^ (E - 52) := by positivity
  rw [← sub_mul, abs_mul, abs_of_pos hg] at hab
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    push_cast; exact (mul_lt_iff_lt_one_left hg).1 hab
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  have : n = m := by rw [abs_lt] at h2; omega
  rw [this]

/-- `|sin x - x| < |x|³/4` for `0 < |x| ≤ 1`. -/
private theorem sin_sub_self_lt {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) : |Real.sin x - x| < |x| ^ 3 / 4 := by
  have pos : ∀ y : ℝ, 0 < y → y ≤ 1 → |Real.sin y - y| < y ^ 3 / 4 := fun y hy hy1 => by
    have h1 := Real.sin_le hy.le
    have h2 := Real.sin_gt_sub_cube hy
    have h3 : 0 < y ^ 3 := by positivity
    rw [abs_of_nonpos (by linarith)]; linarith
  rcases lt_or_gt_of_ne hx0 with h | h
  · have := pos (-x) (by linarith) (by rw [abs_of_neg h] at hx; linarith)
    rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at this
    rwa [abs_of_neg h]
  · have := pos x h (by rwa [abs_of_pos h] at hx)
    rwa [abs_of_pos h]

/-- `roundAt (sin x) = x` for a grid point `0 < |x| < 2^-26`. -/
theorem roundAt_sin_tiny64 {x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (hx : |x| < 1 / 2 ^ 26) :
    Model.roundAt fmt (Real.sin x) = x := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  have hs := sin_sub_self_lt hx0 (by linarith [show (1 : ℝ) / 2 ^ 26 ≤ 1 by norm_num])
  -- `RN(sin x)` is within `|x|³/2` of `x`
  have hd : |Model.roundAt fmt (Real.sin x) - x| < |x| ^ 3 / 2 := by
    have hr := round_nearest hg (Real.sin x)
    have e : Model.roundAt fmt (Real.sin x) - x =
        (Model.roundAt fmt (Real.sin x) - Real.sin x) + (Real.sin x - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_sub_comm x] at hr
    linarith
  have hx2 : |x| ^ 2 < 1 / 2 ^ 52 := by
    have : |x| ^ 2 < (1 / 2 ^ 26) ^ 2 := pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
    linarith [show ((1 : ℝ) / 2 ^ 26) ^ 2 = 1 / 2 ^ 52 by norm_num]
  have hgE : (0 : ℝ) < 2 ^ E := by positivity
  have hE52 : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  have h3 : |x| ^ 3 = |x| * |x| ^ 2 := by ring
  rcases eq_or_lt_of_le hE1 with heq | hgt
  · -- `|x| = 2^E`: the spacing below is `2^(E-53)`
    have hsmall : |x| ^ 3 / 2 < 2 ^ (E - 1 - 52) := by
      rw [show E - 1 - 52 = E - 53 by ring, zpow_sub₀ (by norm_num), h3, heq]
      have : |x| * |x| ^ 2 < |x| * (1 / 2 ^ 52) := mul_lt_mul_of_pos_left hx2 hax
      have e : |x| / (2 : ℝ) ^ (53 : ℤ) = |x| * (1 / 2 ^ 52) / 2 := by
        rw [show ((2 : ℝ) ^ (53 : ℤ)) = 2 * 2 ^ 52 by norm_num]; ring
      rw [e]; linarith
    have hE1m : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
    apply grid_eq_of_close64 (onGrid_roundAt _) hg (E - 1)
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt (Real.sin x))
      rw [abs_sub_comm] at this
      have : (2 : ℝ) ^ (E - 1 - 52) ≤ 2 ^ E / 2 := by
        rw [← hE1m]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [hE1m]; linarith
    · rw [hE1m]; linarith
    · linarith
  · -- `|x| > 2^E`: then `|x| ≥ 2^E + 2^(E-52)` and `RN(sin x)` stays in the binade
    have hsmall : |x| ^ 3 / 2 < 2 ^ (E - 52) := by
      rw [hE52, h3]
      rw [hE1'] at hE2
      have : |x| * |x| ^ 2 < (2 * 2 ^ E) * (1 / 2 ^ 52) :=
        mul_lt_mul'' hE2 hx2 (abs_nonneg _) (by positivity)
      have e : (2 * (2 : ℝ) ^ E) * (1 / 2 ^ 52) = 2 * (2 ^ E / 2 ^ 52) := by ring
      linarith
    have hstep : (2 : ℝ) ^ E + 2 ^ (E - 52) ≤ |x| := by
      obtain ⟨n, hn⟩ := exists_int_of_le hg E hE1
      have hp : (0 : ℝ) < 2 ^ (E - 52) := by positivity
      have hE : (2 : ℝ) ^ E = (2 ^ 52 : ℤ) * 2 ^ (E - 52) := by
        rw [zpow_sub₀ (by norm_num)]; push_cast; field_simp; norm_num
      rw [hn, abs_mul, abs_of_pos hp] at hgt ⊢
      rw [hE] at hgt ⊢
      have hlt : ((2 ^ 52 : ℤ) : ℝ) < |(n : ℝ)| := lt_of_mul_lt_mul_right hgt hp.le
      have hlt' : (2 ^ 52 : ℤ) < |n| := by rw [← Int.cast_abs] at hlt; exact_mod_cast hlt
      have hle : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast hlt'
      push_cast at hle ⊢
      nlinarith
    apply grid_eq_of_close64 (onGrid_roundAt _) hg E
    · have := abs_sub_abs_le_abs_sub x (Model.roundAt fmt (Real.sin x))
      rw [abs_sub_comm] at this
      linarith
    · exact hE1
    · linarith

end Mathri.Sin
