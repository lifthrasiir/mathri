/-
The neighbours of a binary64 grid point `c ≥ 2^E`: the next grid point is at least `c + 2^(E-52)`
(`next_ge`), and it is that one when `c < 2^(E+1)` and `E ≥ -1022` (`onGrid_next`). Rounding falls
on `c` or below short of `c + 2^(E-53)` (`rn_le_of_lt`) and above `c` past it (`lt_rn_of_gt`).
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {c g v : ℝ} {E : ℤ}

/-- A grid point above `c` is at least `2^(E-52)` above it. -/
theorem next_ge (hc : OnGrid c) (hc1 : (2 : ℝ) ^ E ≤ c) (hg : OnGrid g)
    (hcg : c < g) : c + 2 ^ (E - 52) ≤ g := by
  have hp := two_zpow_pos E
  have hq := two_zpow_pos (E - 52)
  obtain ⟨n, rfl⟩ := exists_int_of_le hc E (by rw [abs_of_pos (by linarith)]; exact hc1)
  obtain ⟨k, rfl⟩ := exists_int_of_le hg E (by
    rw [abs_of_pos (by linarith)]; linarith)
  have : (n : ℝ) < k := lt_of_mul_lt_mul_right hcg hq.le
  have : n + 1 ≤ k := by exact_mod_cast this
  have : ((n : ℝ) + 1) ≤ k := by exact_mod_cast this
  have := mul_le_mul_of_nonneg_right this hq.le
  linarith only [this]

/-- `c + 2^(E-52)` is on the grid when `c` is in the binade of `2^E`. -/
theorem onGrid_next (hE : -1022 ≤ E) (hc : OnGrid c) (hc1 : (2 : ℝ) ^ E ≤ c)
    (hc2 : c < 2 ^ (E + 1)) : OnGrid (c + 2 ^ (E - 52)) := by
  have hp := two_zpow_pos E
  have hq := two_zpow_pos (E - 52)
  obtain ⟨n, rfl⟩ := exists_int_of_le hc E (by rw [abs_of_pos (by linarith)]; exact hc1)
  have e53 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hn : (n : ℝ) < 2 ^ 53 := by
    rw [e53] at hc2; exact lt_of_mul_lt_mul_right hc2 hq.le
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hq.le
    linarith only [this, hc1, hp]
  have hn' : n < 2 ^ 53 := by exact_mod_cast hn
  have hn0' : 0 < n := by exact_mod_cast hn0
  have := onGrid_of_int_le (n + 1) (E - 52) (by rw [abs_of_pos (by omega)]; omega) (by omega)
  push_cast at this
  rwa [add_mul, one_mul] at this

/-- Short of `c + 2^(E-53)`, rounding gives at most `c`. -/
theorem rn_le_of_lt (hc : OnGrid c) (hc1 : (2 : ℝ) ^ E ≤ c)
    (hv : v < c + 2 ^ (E - 53)) : Model.roundAt fmt v ≤ c := by
  by_contra hlt
  push Not at hlt
  have hn := next_ge hc hc1 (onGrid_roundAt v) hlt
  have e : (2 : ℝ) ^ (E - 52) = 2 * 2 ^ (E - 53) := by
    rw [show E - 52 = 1 + (E - 53) by ring, zpow_add₀ (by norm_num)]; norm_num
  have hq := two_zpow_pos (E - 53)
  rcases le_or_gt c v with hcv | hcv
  · have d := round_nearest hc v
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at d
    linarith
  · have := Model.roundAt_mono fmt hcv.le
    rw [roundAt_of_onGrid hc] at this
    linarith

/-- Past `c + 2^(E-53)`, rounding gives more than `c`. -/
theorem lt_rn_of_gt (hE : -1022 ≤ E) (hc : OnGrid c) (hc1 : (2 : ℝ) ^ E ≤ c)
    (hc2 : c < 2 ^ (E + 1)) (hv : c + 2 ^ (E - 53) < v) : c < Model.roundAt fmt v := by
  by_contra hle
  push Not at hle
  have hg := onGrid_next hE hc hc1 hc2
  have d := round_nearest hg v
  have e : (2 : ℝ) ^ (E - 52) = 2 * 2 ^ (E - 53) := by
    rw [show E - 52 = 1 + (E - 53) by ring, zpow_add₀ (by norm_num)]; norm_num
  have hq := two_zpow_pos (E - 53)
  rw [abs_of_nonpos (by linarith)] at d
  have := abs_le.1 (le_of_eq (rfl : |c + 2 ^ (E - 52) - v| = _))
  rcases le_or_gt v (c + 2 ^ (E - 52)) with h1 | h1
  · rw [abs_of_nonneg (by linarith)] at d; linarith
  · rw [abs_of_neg (by linarith)] at d; linarith

end Mathri.F64
