/-
Facts about `log (1 + x)` used by the `log2p1` programs: its bounds from both sides, its sign, its
series to degrees 2 and 4 with their remainders, and `1/log 2` between two rationals.
-/
module

public import Mathri.Real.Log2
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Log2p1

/-- `|log (1 + x)| ≥ |x|/(1 + |x|)` for `x > -1`. -/
theorem abs_log_one_add_ge {x : ℝ} (hx : -1 < x) : |x| / (1 + |x|) ≤ |Real.log (1 + x)| := by
  have h1 : 0 < 1 + x := by linarith
  obtain ⟨hlo, hhi⟩ := Mathri.Real.log_bounds h1
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    have e : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
    rw [e] at hlo
    exact hlo.trans (le_abs_self _)
  · rw [abs_of_neg h0]
    have : -x / (1 + -x) ≤ -x := div_le_self (by linarith) (by linarith)
    refine this.trans ?_
    rw [abs_of_neg (by linarith)]
    linarith

/-- `|log (1 + w)| ≤ |w|/(1 - |w|)` for `|w| < 1`. -/
theorem abs_log_one_add_le {w : ℝ} (hw : |w| < 1) : |Real.log (1 + w)| ≤ |w| / (1 - |w|) := by
  have hw' := abs_lt.1 hw
  have h1 : 0 < 1 + w := by linarith
  obtain ⟨hlo, hhi⟩ := Mathri.Real.log_bounds h1
  have hd : 0 < 1 - |w| := by linarith
  have e : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp; ring
  rw [e] at hlo
  rw [abs_le]
  constructor
  · -- `w/(1 + w) ≥ -|w|/(1 - |w|)`
    refine le_trans ?_ hlo
    rw [← neg_div, div_le_div_iff₀ hd h1]
    rcases le_or_gt 0 w with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg h0]; nlinarith
  · refine (by linarith : Real.log (1 + w) ≤ w).trans ?_
    refine (le_abs_self w).trans ?_
    rw [le_div_iff₀ hd]
    nlinarith [abs_nonneg w]

/-- `log (1 + x) < 0` exactly when `x < 0`, for `x > -1`. -/
theorem log_one_add_neg_iff {x : ℝ} (hx : -1 < x) : Real.log (1 + x) < 0 ↔ x < 0 := by
  rw [Real.log_neg_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- The series of `log (1 + w)` to degree 2, with the next term in the remainder. -/
theorem log_one_add_taylor2 {w : ℝ} (hw : |w| < 1) :
    |Real.log (1 + w) - (w - w ^ 2 / 2)| ≤ |w| ^ 3 / 3 + |w| ^ 4 / (1 - |w|) := by
  have h := Mathri.Real.log_one_add_taylor hw 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  have e : Real.log (1 + w) - (w - w ^ 2 / 2) =
      (Real.log (1 + w) - (w + -w ^ 2 / 2 + w ^ 3 / 3)) + w ^ 3 / 3 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : |w ^ 3 / 3| = |w| ^ 3 / 3 := by rw [abs_div, abs_pow]; norm_num
  rw [this]; linarith

/-- The series of `log (1 + w)` to degree 4. -/
theorem log_one_add_taylor4 {w : ℝ} (hw : |w| < 1) :
    |Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4)| ≤ |w| ^ 5 / (1 - |w|) := by
  have h := Mathri.Real.log_one_add_taylor hw 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  convert h using 3; ring

/-- A lower bound of `1/log 2`. -/
def lamLo : ℚ := 1 / Mathri.Real.ln2Hi

/-- An upper bound of `1/log 2`. -/
def lamHi : ℚ := 1 / Mathri.Real.ln2Lo

theorem lam_mem : (lamLo : ℝ) ≤ 1 / Real.log 2 ∧ 1 / Real.log 2 ≤ lamHi := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have h0 : (0 : ℝ) < Mathri.Real.ln2Lo := by norm_num [Mathri.Real.ln2Lo]
  have hl : 0 < Real.log 2 := by linarith
  unfold lamLo lamHi
  push_cast
  exact ⟨one_div_le_one_div_of_le hl h2, one_div_le_one_div_of_le h0 h1⟩

/-- `1/log 2` to about `10^-15`. -/
theorem lam_bounds : (1.442695040888963 : ℝ) ≤ 1 / Real.log 2 ∧ 1 / Real.log 2 ≤ 1.442695040888964 := by
  obtain ⟨h1, h2⟩ := lam_mem
  constructor
  · refine le_trans ?_ h1
    norm_num [lamLo, Mathri.Real.ln2Hi]
  · refine h2.trans ?_
    norm_num [lamHi, Mathri.Real.ln2Lo]

end Mathri.Log2p1
