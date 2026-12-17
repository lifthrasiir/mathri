/-
Facts about `10^x` used by the base-10 exponentials: `log 10` to `2^-126` (`3·log 2 + log (5/4)`,
FloatLib's series), `10^x = 2^(x·log2 10)`, and `log2 10 = log 10 / log 2` between rational bounds.
-/
module

public import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Exp10

set_option linter.constructorNameAsVariable false

/-- A lower bound of `log 10`, within `3·2^-128`. -/
def ln10Lo : ℚ := 783529105480883066805338482703447369890 / 2 ^ 128

/-- An upper bound of `log 10`. -/
def ln10Hi : ℚ := 783529105480883066805338482703447369893 / 2 ^ 128

/-- `log 10 = 3·log 2 + log (5/4)`, both enclosed by FloatLib's series. -/
theorem ln10_mem : (ln10Lo : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ ln10Hi := by
  have h10 : Real.log 10 = 3 * Real.log 2 + Real.log ((5 / 4 : ℚ) : ℝ) := by
    have : (10 : ℝ) = 2 ^ 3 * ((5 / 4 : ℚ) : ℝ) := by push_cast; norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  obtain ⟨a1, a2⟩ := Mathri.Real.log_mem_logSeries (5 / 4) (by norm_num) 45
  obtain ⟨b1, b2⟩ := Mathri.Real.ln2_256
  have c1 : 3 * (Mathri.Real.ln2N256 : ℚ) / 2 ^ 256 +
      (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 45).lo ≥ ln10Lo := by
    unfold ln10Lo Mathri.Real.ln2N256; decide +kernel
  have c2 : 3 * ((Mathri.Real.ln2N256 : ℚ) + 2) / 2 ^ 256 +
      (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 45).hi ≤ ln10Hi := by
    unfold ln10Hi Mathri.Real.ln2N256; decide +kernel
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1' c2'
  rw [h10]
  constructor <;> nlinarith

theorem log10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

/-- `10^x = 2^(x·log2 10)`. -/
theorem exp10_eq_two_rpow (x : ℝ) :
    (10 : ℝ) ^ x = (2 : ℝ) ^ (x * (Real.log 10 / Real.log 2)) := by
  rw [Mathri.Real.two_rpow_eq, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem exp10_pos (x : ℝ) : 0 < (10 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

/-- `log2 10` between `3.3219` and `3.322`. -/
theorem log2_10_mem : 33219 / 10000 < Real.log 10 / Real.log 2 ∧
    Real.log 10 / Real.log 2 < 3322 / 1000 := by
  obtain ⟨a1, a2⟩ := ln10_mem
  obtain ⟨b1, b2⟩ := Mathri.Real.ln2_mem
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : (33219 / 10000 : ℝ) * Mathri.Real.ln2Hi < ln10Lo := by
    unfold Mathri.Real.ln2Hi ln10Lo; norm_num
  have e2 : (ln10Hi : ℝ) < 3322 / 1000 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo ln10Hi; norm_num
  constructor
  · rw [lt_div_iff₀ hL0]; nlinarith
  · rw [div_lt_iff₀ hL0]; nlinarith

/-- `log2 10` between the rational bounds of the enclosures. -/
theorem log2_10_lohi : ((ln10Lo / Mathri.Real.ln2Hi : ℚ) : ℝ) ≤ Real.log 10 / Real.log 2 ∧
    Real.log 10 / Real.log 2 ≤ ((ln10Hi / Mathri.Real.ln2Lo : ℚ) : ℝ) := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  obtain ⟨t1, t2⟩ := ln10_mem
  have hl0 : (0 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : (0 : ℝ) ≤ ln10Lo := by unfold ln10Lo; norm_num
  push_cast
  exact ⟨div_le_div₀ (ht0.trans t1) t1 hL0 l2, div_le_div₀ (ht0.trans (t1.trans t2)) t2 hl0 l1⟩

/-- `x·log 10 < c·log 2` is `x·log2 10 < c`. -/
theorem mul_log10_lt_iff {X c : ℝ} :
    X * Real.log 10 < c * Real.log 2 ↔ X * (Real.log 10 / Real.log 2) < c := by
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, div_lt_iff₀ hL0]

/-- `x·log 10 ≤ c·log 2` is `x·log2 10 ≤ c`. -/
theorem mul_log10_le_iff {X c : ℝ} :
    X * Real.log 10 ≤ c * Real.log 2 ↔ X * (Real.log 10 / Real.log 2) ≤ c := by
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ hL0]

/-- `c·log 2 ≤ x·log 10` is `c ≤ x·log2 10`. -/
theorem le_mul_log10_iff {X c : ℝ} :
    c * Real.log 2 ≤ X * Real.log 10 ↔ c ≤ X * (Real.log 10 / Real.log 2) := by
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [← mul_div_assoc, le_div_iff₀ hL0]

end Mathri.Exp10
