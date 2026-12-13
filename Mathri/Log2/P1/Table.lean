/-
What the `p1` tables of `log2` and `log` share, binary32 and binary64 alike: the base. `b2` selects
base `2` (`L = log 2`) or `e` (`L = 1`); a table entry `Lh + Ll` approximates `-log r / L`, checked
against FloatLib's enclosure of `log r` (and, in base `2`, the enclosure of `log 2`) by `lamB_close`.
-/
module

public import Mathri.Log2.Table
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

/-- `log b`: `log 2` in base `2`, `1` in base `e`. -/
noncomputable def baseL (b2 : Bool) : ℝ := if b2 then Real.log 2 else 1

theorem baseL_true : baseL true = Real.log 2 := rfl
theorem baseL_false : baseL false = 1 := rfl

theorem baseL_bounds (b2 : Bool) : 69 / 100 ≤ baseL b2 ∧ baseL b2 ≤ 1 := by
  cases b2
  · simp only [baseL, Bool.false_eq_true, ↓reduceIte]; norm_num
  · simp only [baseL, ↓reduceIte]
    constructor <;> linarith [Mathri.Real.log2_gt, Mathri.Real.log2_lt]

private theorem baseL_pos (b2 : Bool) : 0 < baseL b2 := by
  have := (baseL_bounds b2).1; linarith

/-- A lower bound of `-log r / L`. -/
def lamLoB (b2 : Bool) (d : ℕ) (r : ℚ) : ℚ := if b2 then lamLo d r else -(logE d r).hi

/-- An upper bound of `-log r / L`. -/
def lamHiB (b2 : Bool) (d : ℕ) (r : ℚ) : ℚ := if b2 then lamHi d r else -(logE d r).lo

/-- A rational within `ε` of both ends of the enclosure is within `ε` of `-log r / L`. -/
theorem lamB_close {b2 : Bool} {d : ℕ} {r q ε : ℚ} (hr0 : 0 < r) (hm1 : |q - lamLoB b2 d r| ≤ ε)
    (hm2 : |q - lamHiB b2 d r| ≤ ε) : |(q : ℝ) - (-Real.log r / baseL b2)| ≤ ε := by
  cases b2
  · simp only [lamLoB, lamHiB, Bool.false_eq_true, ↓reduceIte] at hm1 hm2
    simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]
    obtain ⟨e1, e2⟩ := Mathri.Real.log_mem_logSeries r hr0 d
    have h1 : |((q : ℚ) : ℝ) - ((-(logE d r).hi : ℚ) : ℝ)| ≤ (ε : ℝ) := by exact_mod_cast hm1
    have h2 : |((q : ℚ) : ℝ) - ((-(logE d r).lo : ℚ) : ℝ)| ≤ (ε : ℝ) := by exact_mod_cast hm2
    push_cast at h1 h2
    have e1' : ((logE d r).lo : ℝ) ≤ Real.log r := e1
    have e2' : Real.log r ≤ ((logE d r).hi : ℝ) := e2
    refine abs_sub_le_of_between (a := -((logE d r).hi : ℝ)) (b := -((logE d r).lo : ℝ)) ?_ ?_ h1 h2
    · linarith
    · linarith
  · simp only [lamLoB, lamHiB, ↓reduceIte] at hm1 hm2
    exact lam_close hr0 hm1 hm2

end Mathri.Log2
