/-
Facts about `arsinh` and `arcosh` behind the FMA-free binary64 `asinh_p0` and `acosh_p0`, on real
numbers: from `2^1022` up, `log a + LH` is within `2^-60` of `arsinh a` and of `arcosh a`,
relatively (`asinh_huge_real`, `acosh_huge_real`). There `log(2a)` is within `2^-52` of either
and `|LH - log 2| ≤ 2^-54`, against a logarithm of at least 708.
-/
module

public import Mathri.Asinh.F64.AcoshCore

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `log A ≥ 708` from `A = 2^1022` up, and `log A ≤ 745` for `|log2 A| ≤ 1074`. -/
private theorem log_huge {A : ℝ} (hA : 2 ^ 1022 ≤ A) (hX : |Real.logb 2 A| ≤ 1074) :
    708 ≤ Real.log A ∧ Real.log A ≤ 745 := by
  have hL := Mathri.Real.log2_lt
  have hL1 := Mathri.Real.log2_gt
  have hL0 := Mathri.Real.log2_pos
  refine ⟨?_, ?_⟩
  · have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow] at this; push_cast at this
    linarith only [this, hL1]
  · rw [Mathri.Real.log_eq_logb2]
    have := (abs_le.1 hX).2
    nlinarith only [this, hL, hL0, (abs_le.1 hX).1]

/-- **`asinh` from `2^1022` up**: `log a + LH` within `2^-60·arsinh a`. -/
theorem asinh_huge_real {A LH : ℝ} (hA : 2 ^ 1022 ≤ A) (hX : |Real.logb 2 A| ≤ 1074)
    (hLH : |LH - Real.log 2| ≤ 1 / 2 ^ 54) (hLH0 : 0 ≤ LH) (hLH1 : LH ≤ 7 / 10) :
    |Real.log A + LH - Real.arsinh A| ≤ Real.arsinh A / 2 ^ 60 ∧ |LH| ≤ Real.arsinh A / 16 ∧
      1 / 2 ^ 28 ≤ Real.arsinh A ∧ Real.arsinh A ≤ 750 := by
  obtain ⟨hlA, hlA1⟩ := log_huge hA hX
  have hA25 : (2 : ℝ) ^ 25 ≤ A := le_trans (by norm_num) hA
  clear hA hX
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA25
  set q := √(1 + A ^ 2) with hqd
  have hqS : q ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqA : A ≤ q := by nlinarith only [hqS, hq0, hA0]
  have hT : 0 < A + q := by linarith only [hA0, hq0]
  have hLT : Real.arsinh A = Real.log (A + q) := rfl
  have e2 : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have d0 : Real.log (2 * A) ≤ Real.log (A + q) :=
    Real.log_le_log (by positivity) (by linarith only [hqA])
  have d1 : Real.log (A + q) - Real.log (2 * A) ≤ 1 / 2 ^ 52 := by
    have k := Real.log_le_sub_one_of_pos (div_pos hT (by positivity : (0 : ℝ) < 2 * A))
    rw [Real.log_div hT.ne' (by positivity)] at k
    have : (A + q) / (2 * A) - 1 ≤ 1 / 2 ^ 52 := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      have h1 : (q - A) * (q + A) = 1 := by nlinarith only [hqS]
      have h2 : (q - A) * (2 * A) ≤ 1 := by nlinarith only [h1, hqA, hq0, hA0]
      have h3 : (1 : ℝ) ≤ 1 / 2 ^ 52 * (2 * A) * (2 * A) := by nlinarith only [hA25]
      nlinarith only [h2, h3, hA0, hqA]
    linarith only [k, this]
  rw [hLT]
  obtain ⟨g1, g2⟩ := abs_le.1 hLH
  have hl2 := Mathri.Real.log2_lt
  refine ⟨?_, ?_, by linarith only [d0, e2, hlA, Mathri.Real.log2_pos], ?_⟩
  · rw [abs_le]; constructor <;> linarith only [g1, g2, d0, d1, e2, hlA, Mathri.Real.log2_pos]
  · rw [abs_of_nonneg hLH0]; linarith only [hLH1, d0, e2, hlA, Mathri.Real.log2_pos]
  · linarith only [d1, e2, hlA1, hl2]

/-- **`acosh` from `2^1022` up**: `log x + LH` within `2^-60·arcosh x`. -/
theorem acosh_huge_real {A LH : ℝ} (hA : 2 ^ 1022 ≤ A) (hX : |Real.logb 2 A| ≤ 1074)
    (hLH : |LH - Real.log 2| ≤ 1 / 2 ^ 54) (hLH0 : 0 ≤ LH) (hLH1 : LH ≤ 7 / 10) :
    |Real.log A + LH - Real.arcosh A| ≤ Real.arcosh A / 2 ^ 60 ∧ |LH| ≤ Real.arcosh A / 16 ∧
      1 / 2 ^ 28 ≤ Real.arcosh A ∧ Real.arcosh A ≤ 750 := by
  obtain ⟨hlA, hlA1⟩ := log_huge hA hX
  have hA25 : (2 : ℝ) ^ 25 ≤ A := le_trans (by norm_num) hA
  clear hA hX
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA25
  set q := √(A ^ 2 - 1) with hqd
  have hqS : q ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hA25])
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqA : q ≤ A := by nlinarith only [hqS, hq0, hA0]
  have hqA1 : A - 1 ≤ q := by nlinarith only [hqS, hq0, hA25]
  have hT : 0 < A + q := by linarith only [hA0, hq0]
  have hLT : Real.arcosh A = Real.log (A + q) := rfl
  have e2 : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have d0 : Real.log (A + q) ≤ Real.log (2 * A) := Real.log_le_log hT (by linarith only [hqA])
  have d1 : Real.log (2 * A) - Real.log (A + q) ≤ 6 / 5 / 2 ^ 52 := by
    have k := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 2 * A) hT)
    rw [Real.log_div (by positivity) hT.ne'] at k
    have : 2 * A / (A + q) - 1 ≤ 6 / 5 / 2 ^ 52 := by
      rw [div_sub_one hT.ne', div_le_iff₀ hT]
      have h1 : (A - q) * (A + q) = 1 := by nlinarith only [hqS]
      have h3 : (1 : ℝ) ≤ 6 / 5 / 2 ^ 52 * (A + q) * (A + q) := by nlinarith only [hA25, hqA1]
      nlinarith only [h1, h3, hqA, hq0, hA0, hT]
    linarith only [k, this]
  rw [hLT]
  obtain ⟨g1, g2⟩ := abs_le.1 hLH
  have hl2 := Mathri.Real.log2_lt
  have hl0 := Mathri.Real.log2_pos
  refine ⟨?_, ?_, by linarith only [d1, e2, hlA, hl0], ?_⟩
  · rw [abs_le]; constructor <;> linarith only [g1, g2, d0, d1, e2, hlA, Mathri.Real.log2_pos]
  · rw [abs_of_nonneg hLH0]; linarith only [hLH1, d1, e2, hlA, hl0]
  · linarith only [d0, e2, hlA1, hl2]

end Mathri.Asinh
