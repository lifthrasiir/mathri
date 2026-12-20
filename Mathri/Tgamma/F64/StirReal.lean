/-
Stirling's series of `log2 Γ(y)` with eleven corrections, for `y ≥ 17/2` (`stir_log2`):

    log2 Γ(y) = (y - 1/2)·log2 y - y/log 2 + log(2π)/(2 log 2) + stQ(4/y)/log 2 + E,  |E| ≤ 2^-59
    stQ(q) = q·Σ_{i<11} A_i·(q²)^i,   A_i = B_{2i+2}/((2i+2)(2i+1)·4^(2i+1))

from `Mathri.Real.abs_stirEK_le` (`K = 11`). The scaling `q = 4/y` keeps `q² ≤ 1/4`.
-/
module

public import Mathri.Real.StirlingK
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Tgamma

open _root_.Real Finset

/-- `A_i = B_{2i+2}/((2i+2)(2i+1)·4^(2i+1))`, `i < 11`. -/
def stA : List ℚ := [1 / 48, -1 / 23040, 1 / 1290240, -1 / 27525120, 1 / 311427072,
  -691 / 1511459389440, 1 / 10468982784, -3617 / 131425999257600, 43867 / 4195117896302592,
  -174611 / 34469689530777600, 77683 / 25491077578358784]

/-- The corrections in `q = 4/y`. -/
noncomputable def stQ (q : ℝ) : ℝ := q * ∑ i ∈ range 11, (stA.getD i 0 : ℝ) * (q ^ 2) ^ i

private theorem stA_tab : ((List.range 11).all fun i =>
    stA.getD i 0 = (FloatLib.Numerics.bernoulliTable 23).getD (2 * i + 2) 0 /
      ((2 * i + 2) * (2 * i + 1) * 4 ^ (2 * i + 1))) = true := by
  decide +kernel

private theorem stA_eq {i : ℕ} (hi : i < 11) :
    (stA.getD i 0 : ℝ) = Mathri.Real.stirA i / 4 ^ (2 * i + 1) := by
  have h := List.all_eq_true.1 stA_tab i (List.mem_range.2 hi)
  simp only [decide_eq_true_eq] at h
  rw [h, FloatLib.Numerics.getD_bernoulliTable (by omega), Mathri.Real.stirA,
    bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  push_cast
  field_simp

/-- The corrections are `stQ (4/y)`. -/
theorem stirCorrK_eq {y : ℝ} (hy : 0 < y) : Mathri.Real.stirCorrK 11 y = stQ (4 / y) := by
  unfold Mathri.Real.stirCorrK stQ
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [stA_eq (mem_range.1 hi)]
  have hy0 : y ≠ 0 := hy.ne'
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

/-- `|E(y)| ≤ 2^-59·log 2` from `y = 17/2` on. -/
private theorem stirE_small {y : ℝ} (hy : 17 / 2 ≤ y) :
    |Mathri.Real.stirEK 11 y| ≤ 6931 / 10000 / 2 ^ 59 := by
  refine (Mathri.Real.abs_stirEK_le (by norm_num) (by linarith only [hy])).trans ?_
  unfold Mathri.Real.stirDK
  have hpi : (628 / 100 : ℝ) ^ 22 ≤ (2 * π) ^ 22 := by
    have := pi_gt_d2
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 22
  have hy7 : (17 / 2 : ℝ) ^ 21 ≤ y ^ 21 := pow_le_pow_left₀ (by norm_num) hy 21
  norm_num only [Nat.factorial]
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (0 : ℝ) < (628 / 100) ^ 22 := by norm_num
  have h2 := mul_le_mul hpi (mul_le_mul_of_nonneg_left hy7 (by norm_num : (0 : ℝ) ≤ 21)) (by positivity)
    (by positivity)
  nlinarith only [h2, h1]

/-- **Stirling's series of `log2 Γ`** with eleven corrections, from `y = 17/2` on. -/
theorem stir_log2 {y : ℝ} (hy : 17 / 2 ≤ y) :
    |_root_.Real.logb 2 (_root_.Real.Gamma y) - ((y - 1 / 2) * _root_.Real.logb 2 y -
      y / _root_.Real.log 2 + _root_.Real.log (2 * π) / (2 * _root_.Real.log 2) +
      stQ (4 / y) / _root_.Real.log 2)| ≤ 1 / 2 ^ 59 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl2 : 6931 / 10000 < _root_.Real.log 2 := by
    have := _root_.Real.log_two_gt_d9; linarith only [this]
  have hE := stirE_small hy
  have e : _root_.Real.logb 2 (_root_.Real.Gamma y) - ((y - 1 / 2) * _root_.Real.logb 2 y -
      y / _root_.Real.log 2 + _root_.Real.log (2 * π) / (2 * _root_.Real.log 2) + stQ (4 / y) / _root_.Real.log 2) =
      Mathri.Real.stirEK 11 y / _root_.Real.log 2 := by
    unfold Mathri.Real.stirEK Mathri.Real.stirMain _root_.Real.logb
    rw [stirCorrK_eq hy0]
    field_simp
    ring
  have hl0 : 0 < _root_.Real.log 2 := by linarith only [hl2]
  rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
  have : 6931 / 10000 / 2 ^ 59 ≤ 1 / 2 ^ 59 * _root_.Real.log 2 := by linarith only [hl2]
  linarith only [hE, this]

end Mathri.Tgamma
