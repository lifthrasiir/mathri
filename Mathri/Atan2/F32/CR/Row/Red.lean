/-
From the words to the quotient: for `lo ≤ hi`, words of normal binary32, the quotient of the values
lies between the ends of the row `(lo - hi + 25·2^23)/2^19` (`quot_range`).
-/
module

public import Mathri.Atan2.F32.CR.Row.Check
public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F32 (wordAbs32)

/-- `f1 ≥ f2`: the quotient of the significands, `r = f1 - f2`, `k = r/2^19`. -/
private theorem range1 {f1 f2 k : ℝ} (h1 : f1 ≤ 8388608) (h2 : 0 ≤ f2) (hk : 0 ≤ k)
    (h3 : 524288 * k ≤ f1 - f2) (h4 : f1 - f2 ≤ 524288 * (k + 1)) (hk1 : k ≤ 15) :
    32 / (32 - k) ≤ (8388608 + f1) / (8388608 + f2) ∧
      (8388608 + f1) / (8388608 + f2) ≤ (17 + k) / 16 := by
  have p1 := mul_nonneg hk (sub_nonneg.2 h1)
  have p2 := mul_nonneg hk h2
  constructor
  · rw [div_le_div_iff₀ (by linarith only [hk1]) (by linarith only [h2])]
    linarith only [p1, h3]
  · rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]
    linarith only [p2, h4, h2]

/-- `f1 < f2`: `r = 2^23 + f1 - f2`. -/
private theorem range2 {f1 f2 k : ℝ} (h1 : 0 ≤ f1) (h2 : f2 ≤ 8388608) (hf2 : 0 ≤ f2) (hk : 0 ≤ k)
    (h3 : 524288 * k ≤ 8388608 + f1 - f2) (h4 : 8388608 + f1 - f2 ≤ 524288 * (k + 1)) (hk1 : k ≤ 15) :
    32 / (32 - k) ≤ 2 * ((8388608 + f1) / (8388608 + f2)) ∧
      2 * ((8388608 + f1) / (8388608 + f2)) ≤ (17 + k) / 16 := by
  have p1 := mul_nonneg (sub_nonneg.2 hk1) h1
  have p2 := mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 (h4.trans' (by linarith only [h2] :
    f1 ≤ 8388608 + f1 - f2)))
  have p3 := mul_nonneg (by linarith only [hk] : 0 ≤ 17 + k) (sub_nonneg.2 h4)
  rw [← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ (by linarith only [hk1]) (by linarith only [hf2])]
    linarith only [p1, h3, h1]
  · rw [div_le_div_iff₀ (by linarith only [hf2]) (by norm_num)]
    linarith only [p2, p3]

private theorem scale {m1 m2 P : ℝ} (hP : P ≠ 0) (n : ℕ) :
    m1 * P / (m2 * (P * 2 ^ n)) = m1 / m2 / 2 ^ n := by
  rw [div_div, show m2 * (P * 2 ^ n) = m2 * 2 ^ n * P by ring, mul_div_mul_right _ _ hP]

/-- **The quotient lies between the ends of its row.** -/
theorem quot_range {L H : ℕ} (h1 : L ≤ H) (h2 : H ≤ L + 0x0c800000) :
    ((qlo ((L + 0x0c800000 - H) / 2 ^ 19) : ℚ) : ℝ) ≤ wordAbs32 L / wordAbs32 H ∧
      wordAbs32 L / wordAbs32 H ≤ ((qhi ((L + 0x0c800000 - H) / 2 ^ 19) : ℚ) : ℝ) := by
  set i := (L + 0x0c800000 - H) / 2 ^ 19 with hi
  set k := i % 16 with hk
  have hk15 : (k : ℝ) ≤ 15 := by exact_mod_cast (by omega : k ≤ 15)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have f1h : ((L % 2 ^ 23 : ℕ) : ℝ) ≤ 8388608 := by exact_mod_cast (by omega : L % 2 ^ 23 ≤ 8388608)
  have f2h : ((H % 2 ^ 23 : ℕ) : ℝ) ≤ 8388608 := by exact_mod_cast (by omega : H % 2 ^ 23 ≤ 8388608)
  have f10 : (0 : ℝ) ≤ ((L % 2 ^ 23 : ℕ) : ℝ) := Nat.cast_nonneg _
  have f20 : (0 : ℝ) ≤ ((H % 2 ^ 23 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hP := F32.two_zpow_pos ((L / 2 ^ 23 : ℕ) - 150)
  have el : ((qlo i : ℚ) : ℝ) = 32 / (32 - k) / 2 ^ (25 - i / 16) := by unfold qlo; push_cast; rfl
  have eh : ((qhi i : ℚ) : ℝ) = (17 + k) / 16 / 2 ^ (25 - i / 16) := by unfold qhi; push_cast; rfl
  rw [el, eh]
  unfold wordAbs32
  rw [Nat.cast_add, Nat.cast_add, show ((2 ^ 23 : ℕ) : ℝ) = 8388608 by norm_num]
  by_cases hc : H % 2 ^ 23 ≤ L % 2 ^ 23
  · have hE : H / 2 ^ 23 = L / 2 ^ 23 + (25 - i / 16) := by omega
    have eP : (2 : ℝ) ^ (((H / 2 ^ 23 : ℕ) : ℤ) - 150) =
        2 ^ (((L / 2 ^ 23 : ℕ) : ℤ) - 150) * 2 ^ (25 - i / 16) := by
      rw [← zpow_natCast (2 : ℝ) (25 - i / 16), ← zpow_add₀ (by norm_num)]; congr 1; omega
    have r1 : 524288 * k + H % 2 ^ 23 ≤ L % 2 ^ 23 := by omega
    have r2 : L % 2 ^ 23 ≤ 524288 * (k + 1) + H % 2 ^ 23 := by omega
    have r1' : 524288 * (k : ℝ) + ((H % 2 ^ 23 : ℕ) : ℝ) ≤ ((L % 2 ^ 23 : ℕ) : ℝ) := by exact_mod_cast r1
    have r2' : ((L % 2 ^ 23 : ℕ) : ℝ) ≤ 524288 * ((k : ℝ) + 1) + ((H % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast r2
    obtain ⟨g1, g2⟩ := range1 f1h f20 hk0 (by linarith only [r1']) (by linarith only [r2']) hk15
    rw [eP, scale hP.ne']
    exact ⟨div_le_div_of_nonneg_right g1 (by positivity), div_le_div_of_nonneg_right g2 (by positivity)⟩
  · have hE : H / 2 ^ 23 + 1 = L / 2 ^ 23 + (25 - i / 16) := by omega
    obtain ⟨n, hn⟩ : ∃ n, 25 - i / 16 = n + 1 := ⟨24 - i / 16, by omega⟩
    rw [hn] at hE ⊢
    have eP : (2 : ℝ) ^ (((H / 2 ^ 23 : ℕ) : ℤ) - 150) =
        2 ^ (((L / 2 ^ 23 : ℕ) : ℤ) - 150) * 2 ^ n := by
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num)]; congr 1; omega
    have r1 : 524288 * k + H % 2 ^ 23 ≤ 8388608 + L % 2 ^ 23 := by omega
    have r2 : 8388608 + L % 2 ^ 23 ≤ 524288 * (k + 1) + H % 2 ^ 23 := by omega
    have r1' : 524288 * (k : ℝ) + ((H % 2 ^ 23 : ℕ) : ℝ) ≤ 8388608 + ((L % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast r1
    have r2' : 8388608 + ((L % 2 ^ 23 : ℕ) : ℝ) ≤ 524288 * ((k : ℝ) + 1) + ((H % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast r2
    obtain ⟨g1, g2⟩ := range2 f10 f2h f20 hk0 (by linarith only [r1']) (by linarith only [r2']) hk15
    rw [eP, scale hP.ne', pow_succ, show ∀ x : ℝ, x / 2 ^ n = 2 * x / (2 ^ n * 2) by intro x; field_simp]
    exact ⟨div_le_div_of_nonneg_right g1 (by positivity), div_le_div_of_nonneg_right g2 (by positivity)⟩

theorem row_lt {L H : ℕ} (h1 : L ≤ H) : (L + 0x0c800000 - H) / 2 ^ 19 < 401 := by omega

end Mathri.Atan2.Row
