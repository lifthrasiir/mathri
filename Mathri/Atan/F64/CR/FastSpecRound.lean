/-
The special results of the correctly rounded binary64 `atan`, `asin` and `acos` are correctly
rounded:

* `fk_rn_tiny`: a real within `(3/4)·2^-54·|x|` of a nonzero binary64 `x` rounds to `x`; so do
  `arctan x` for `|x| ≤ 2^-27` (`fk_atan_small`) and `arcsin x` for `|x| ≤ 2^-26`
  (`fk_asin_small`);
* `fk_rn_near`: a real within half the spacing of a grid point `c` in the binade of `c` rounds to
  `c`; so `π/2 - 2^-54 ≤ v ≤ π/2 + 2^-55·(1 + 2^-50)` rounds to `RN(π/2)` (`fk_rn_PI2`) and `π`
  to `RN(π)` (`fk_rn_PI`).
-/
module

public import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.SpecReal
import Mathri.Sin.F64.CR.Tiny
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A grid point strictly above `2^E` is at least `2^E + 2^(E-52)`. -/
private theorem fk_step {x : ℝ} (hg : OnGrid x) (E : ℤ) (hE1 : (2 : ℝ) ^ E ≤ |x|) (hgt : (2 : ℝ) ^ E < |x|) :
    (2 : ℝ) ^ E + 2 ^ (E - 52) ≤ |x| := by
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

/-- **Near a grid point**: `v` within less than half the spacing `2^(E-52)` of a grid point `c`
with `2^E + 2^(E-52) ≤ |c|` rounds to `c`. -/
theorem fk_rn_near {c v : ℝ} (hc : OnGrid c) (E : ℤ) (hE : (2 : ℝ) ^ E + 2 ^ (E - 52) ≤ |c|)
    (h : 2 * |v - c| < 2 ^ (E - 52)) : Model.roundAt fmt v = c := by
  have hr := round_nearest hc v
  rw [abs_sub_comm c v] at hr
  have hd : |Model.roundAt fmt v - c| < 2 ^ (E - 52) := by
    have := abs_sub_le (Model.roundAt fmt v) v c; linarith only [this, hr, h]
  have h2 := abs_sub_abs_le_abs_sub c (Model.roundAt fmt v)
  rw [abs_sub_comm] at h2
  exact Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hc E (by linarith only [h2, hd, hE])
    (by linarith only [hE, show (0 : ℝ) < 2 ^ (E - 52) by positivity]) hd

/-- **Tiny**: `v` within `(3/4)·2^-54·|x|` of a nonzero grid point `x` rounds to `x`. -/
theorem fk_rn_tiny {v x : ℝ} (hg : OnGrid x) (hx0 : x ≠ 0) (h : |v - x| ≤ 3 / 4 * (|x| / 2 ^ 54)) :
    Model.roundAt fmt v = x := by
  obtain ⟨E, hE1, hE2⟩ := exists_binade hx0
  have hax : 0 < |x| := abs_pos.2 hx0
  have hr := round_nearest hg v
  rw [abs_sub_comm x v] at hr
  have hd : |Model.roundAt fmt v - x| ≤ 3 / 2 * (|x| / 2 ^ 54) := by
    have := abs_sub_le (Model.roundAt fmt v) v x; linarith only [this, hr, h]
  have h2 := abs_sub_abs_le_abs_sub x (Model.roundAt fmt v)
  rw [abs_sub_comm] at h2
  have hE53 : (2 : ℝ) ^ (E - 1 - 52) = 2 ^ E / 2 ^ 53 := by
    rw [show E - 1 - 52 = E - 53 by ring, zpow_sub₀ (by norm_num)]; norm_num
  have hE52 : (2 : ℝ) ^ (E - 52) = 2 ^ E / 2 ^ 52 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  have hE1m : (2 : ℝ) ^ (E - 1) = 2 ^ E / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
  have hE1' : (2 : ℝ) ^ (E + 1) = 2 * 2 ^ E := by rw [zpow_add_one₀ (by norm_num)]; ring
  rcases eq_or_lt_of_le hE1 with heq | hgt
  · apply Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg (E - 1)
    · rw [hE1m]; linarith only [h2, hd, heq, hax]
    · rw [hE1m]; linarith only [heq, hax]
    · rw [hE53]; linarith only [hd, heq, hax]
  · have hs := fk_step hg E hE1 hgt
    have hp : (0 : ℝ) < 2 ^ E := by positivity
    have hd' : |Model.roundAt fmt v - x| < 2 ^ (E - 52) := by
      rw [hE52]; rw [hE1'] at hE2; linarith only [hd, hE2, hp]
    exact Mathri.Sin.grid_eq_of_close64 (onGrid_roundAt _) hg E
      (by linarith only [h2, hd', hs]) hE1 hd'

/-- `|arctan x - x| ≤ (3/4)·2^-54·|x|` for `|x| ≤ 2^-27`. -/
theorem fk_atan_small {x : ℝ} (h : |x| ≤ 1 / 2 ^ 27) :
    |Real.arctan x - x| ≤ 3 / 4 * (|x| / 2 ^ 54) := by
  have hx1 : |x| < 1 := h.trans_lt (by norm_num)
  have he : |Real.arctan x - (x - x ^ 3 / 3)| ≤ |x| * (x ^ 2) ^ 2 / (1 - x ^ 2) := by
    have := Mathri.Real.atan_series_err hx1 2
    convert this using 3
    simp [Finset.sum_range_succ]; ring
  have hs : x ^ 2 ≤ 1 / 2 ^ 54 := by
    rw [← sq_abs]
    calc |x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
      _ = 1 / 2 ^ 54 := by norm_num
  have hs0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hxs : 0 ≤ |x| * x ^ 2 := by positivity
  have h1 : |x| * (x ^ 2) ^ 2 / (1 - x ^ 2) ≤ |x| * x ^ 2 * (1 / 2 ^ 53) := by
    rw [div_le_iff₀ (by linarith only [hs])]
    have : x ^ 2 ≤ 1 / 2 ^ 53 * (1 - x ^ 2) := by linarith only [hs]
    have := mul_le_mul_of_nonneg_left this hxs
    linarith only [this]
  have h3 : |x ^ 3 / 3| = |x| * x ^ 2 / 3 := by
    rw [abs_div, abs_pow, show |x| ^ 3 = |x| * |x| ^ 2 by ring, sq_abs]; norm_num
  have h4 : |x| * x ^ 2 ≤ |x| * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hs (abs_nonneg x)
  have h5 := abs_sub_le (Real.arctan x) (x - x ^ 3 / 3) x
  rw [show x - x ^ 3 / 3 - x = -(x ^ 3 / 3) by ring, abs_neg, h3] at h5
  linarith only [h5, he, h1, h4, hxs]

/-- `|arcsin x - x| ≤ (3/4)·2^-54·|x|` for `|x| ≤ 2^-26`. -/
theorem fk_asin_small {x : ℝ} (h : |x| ≤ 1 / 2 ^ 26) :
    |Real.arcsin x - x| ≤ 3 / 4 * (|x| / 2 ^ 54) := by
  have ht := sp64_asin_tiny h
  have h2 : |Real.arcsin x| ≤ 2 * |x| := sp64_asin_small h
  have hx1 : |x| ≤ 1 := h.trans (by norm_num)
  have hsin : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (abs_le.1 hx1).1 (abs_le.1 hx1).2
  generalize Real.arcsin x = y at ht h2 hsin ⊢
  have hyx : |y| ≤ |x| * (1 + 1 / 2 ^ 52) := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at ht
    linarith only [this, ht, h2]
  have hB : |y| ≤ 1 / 2 ^ 26 * (1 + 1 / 2 ^ 52) := by
    have := mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 52)
    linarith only [hyx, this]
  have sb := Real.sin_bound (x := y) (hB.trans (by norm_num))
  rw [hsin] at sb
  have hy3 : |y ^ 3 / 6| = |y| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  have h5 := abs_sub_le y (y - y ^ 3 / 6) x
  rw [show y - (y - y ^ 3 / 6) = y ^ 3 / 6 by ring, hy3, abs_sub_comm (y - y ^ 3 / 6)] at h5
  have ht0 := abs_nonneg y
  generalize |y| = t at hyx hB sb h5 ht0
  have t2 : t ^ 2 ≤ (1 / 2 ^ 26 * (1 + 1 / 2 ^ 52)) ^ 2 := pow_le_pow_left₀ ht0 hB 2
  have t4 : t ^ 4 ≤ (1 / 2 ^ 26 * (1 + 1 / 2 ^ 52)) ^ 4 := pow_le_pow_left₀ ht0 hB 4
  have hB2 : (1 / 2 ^ 26 * (1 + 1 / 2 ^ 52) : ℝ) ^ 2 ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 50) := by norm_num
  have hB4 : (1 / 2 ^ 26 * (1 + 1 / 2 ^ 52) : ℝ) ^ 4 ≤ 1 / 2 ^ 100 := by norm_num
  have t3 : t ^ 3 ≤ t * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 50)) := by
    rw [show t ^ 3 = t * t ^ 2 by ring]; exact mul_le_mul_of_nonneg_left (t2.trans hB2) ht0
  have t5 : t ^ 5 ≤ t * (1 / 2 ^ 100) := by
    rw [show t ^ 5 = t * t ^ 4 by ring]; exact mul_le_mul_of_nonneg_left (t4.trans hB4) ht0
  have hx0 := abs_nonneg x
  linarith only [h5, sb, t3, t5, hyx, hx0]

/-- **`π/2`**: `π/2 - 2^-54 ≤ v ≤ π/2 + 2^-55·(1 + 2^-50)` rounds to `RN(π/2)`. -/
theorem fk_rn_PI2 {v : ℝ} (h0 : Real.pi / 2 - 1 / 2 ^ 54 ≤ v)
    (h1 : v ≤ Real.pi / 2 + 1 / 2 ^ 55 * (1 + 1 / 2 ^ 50)) :
    Model.roundAt fmt v = val (d64 wPI2h) := by
  rw [sp64_PI2h.2]
  have hg : OnGrid (884279719003555 / 2 ^ 49 : ℝ) := by
    have := onGrid_of_int 884279719003555 (-49) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  obtain ⟨p1, p2⟩ := Mathri.Real.pi_mem96
  refine fk_rn_near hg 0 (by norm_num [abs_of_pos]) ?_
  rw [show (0 : ℤ) - 52 = -52 by norm_num, zpow_neg]
  have : |v - 884279719003555 / 2 ^ 49| ≤ 1 / 2 ^ 53 * (7 / 8) :=
    abs_le.2 ⟨by linarith only [h0, p1, p2], by linarith only [h1, p1, p2]⟩
  norm_num at this ⊢; linarith only [this]

/-- **`π`** rounds to `RN(π)`. -/
theorem fk_rn_PI : Model.roundAt fmt Real.pi = val (d64 wPIh) := by
  rw [sp64_PIh.2]
  have hg : OnGrid (884279719003555 / 2 ^ 48 : ℝ) := by
    have := onGrid_of_int 884279719003555 (-48) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  obtain ⟨p1, p2⟩ := Mathri.Real.pi_mem96
  refine fk_rn_near hg 1 (by norm_num [abs_of_pos]) ?_
  rw [show (1 : ℤ) - 52 = -51 by norm_num, zpow_neg]
  have : |Real.pi - 884279719003555 / 2 ^ 48| ≤ 1 / 2 ^ 52 * (5 / 8) :=
    abs_le.2 ⟨by linarith only [p1, p2], by linarith only [p1, p2]⟩
  norm_num at this ⊢; linarith only [this]

end Mathri.Atan
