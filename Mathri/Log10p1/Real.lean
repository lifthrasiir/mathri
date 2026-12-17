/-
Facts about `log10(1 + x)`: `1/ln 10` within `2^-61` of a rational (`invLn10_near`, from
`log 10 = 3·log 2 + log(5/4)`, the 128-bit enclosure of `log 2` and the series of `log(5/4)`), and
`log10(1 + x) = log(1 + x)·(1/ln 10)`.
-/
module

public import Mathri.Log10p1.Spec
import Mathri.Real.Log2
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Log10p1

/-- `1/ln 10`, rounded to a multiple of `2^-70`. -/
def invLn10Q : ℚ := 512724426258788528807 / 2 ^ 70

theorem log10_eq : Real.log 10 = 3 * Real.log 2 + Real.log (1 + 1 / 4) := by
  have h : (10 : ℝ) = 2 ^ 3 * (1 + 1 / 4) := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

/-- `log 10` between two rationals. -/
theorem log10_mem : (2302585092994045683 / 10 ^ 18 : ℝ) ≤ Real.log 10 ∧
    Real.log 10 ≤ 2302585092994045685 / 10 ^ 18 := by
  have h2 := Mathri.Real.ln2_mem
  have h5 := Mathri.Real.log_one_add_taylor (w := 1 / 4) (by norm_num) 30
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h5
  norm_num at h5 h2
  rw [abs_le] at h5
  obtain ⟨a, b⟩ := h5
  rw [log10_eq]
  unfold Mathri.Real.ln2Lo Mathri.Real.ln2Hi at h2
  norm_num at h2
  constructor <;> linarith only [a, b, h2.1, h2.2]

theorem log10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

/-- **`1/ln 10` within `2^-61` of `invLn10Q`.** -/
theorem invLn10_near : |1 / Real.log 10 - invLn10Q| ≤ 1 / 2 ^ 61 := by
  obtain ⟨h1, h2⟩ := log10_mem
  have hp := log10_pos
  unfold invLn10Q
  push_cast
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    nlinarith only [h2]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith only [h1]

theorem l10p1_eq (x : ℝ) : l10p1 x = Real.log (1 + x) * (1 / Real.log 10) := by
  unfold l10p1 Real.logb; ring

end Mathri.Log10p1
