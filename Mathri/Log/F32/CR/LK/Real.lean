/-
The real functions behind the kernel `LK` (`Mathri.Log.F32.CR.LK.Fn`): the cubic
`w + c2·w² + c3·w³` against `log (1 + w)` on `|w| ≤ 1/509`.

With `W = 1/509`, `c2 = -1/2 - a`, `a ≈ (√2 - 1)·W²/2`, balances the terms `a·w²` and `w⁴/4`, and
`c3 = 1/3 + b` does so for the odd ones: the error is at most `2^-40.4`.
-/
module

import Mathri.Real.Log2
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log.LK

/-- `c2 = -1/2 - a`. -/
def cA : ℚ := 799 / 10 ^ 9

/-- `c3 = 1/3 + b`. -/
def cB : ℚ := 670 / 10 ^ 9

/-- The quartic part: `|a·t - t²/4| ≤ 2^-40.5` for `t = w²`. -/
private theorem quart {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 259081) :
    |(799 / 10 ^ 9 : ℝ) * t - t ^ 2 / 4| ≤ 6406 / 10 ^ 16 := by
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg h0 (sub_nonneg.2 h1), h1]
  · nlinarith only [sq_nonneg (t / 2 - 799 / 10 ^ 9)]

/-- The quintic part. -/
private theorem quint {t w : ℝ} (hw : |w| ≤ 1 / 509) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 259081) :
    |w * (t * (t / 5 - 670 / 10 ^ 9))| ≤ 1 / 2 ^ 47 := by
  have hb : |t / 5 - 670 / 10 ^ 9| ≤ 670 / 10 ^ 9 := by
    rw [abs_le]; constructor <;> linarith only [h0, h1]
  have h2 : |t * (t / 5 - 670 / 10 ^ 9)| ≤ 1 / 259081 * (670 / 10 ^ 9) := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h1 hb (abs_nonneg _) (by norm_num)
  rw [abs_mul]
  exact (mul_le_mul hw h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- **The cubic**: within `6.5·10^-13 < 2^-40.4` of `log (1 + w)` for `|w| ≤ 1/509`. -/
theorem cubic_err {w : ℝ} (hw : |w| ≤ 1 / 509) :
    |w + (-1 / 2 - (cA : ℝ)) * w ^ 2 + (1 / 3 + (cB : ℝ)) * w ^ 3 - Real.log (1 + w)| ≤
      65 / 10 ^ 14 := by
  have h := Mathri.Real.log_one_add_taylor (w := w) (by linarith only [hw]) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  have ht0 : 0 ≤ w ^ 2 := sq_nonneg w
  have ht : w ^ 2 ≤ 1 / 259081 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg w) hw 2).trans (by norm_num)
  have h6 : |w| ^ (5 + 1) / (1 - |w|) ≤ 1 / 2 ^ 53 := by
    have a1 : |w| ^ (5 + 1) ≤ (1 / 509) ^ 6 := pow_le_pow_left₀ (abs_nonneg w) hw 6
    rw [div_le_iff₀ (by linarith only [hw])]
    linarith only [a1, hw, show ((1 : ℝ) / 509) ^ 6 ≤ 1 / 2 ^ 53 * (508 / 509) by norm_num]
  have hq := quart ht0 ht
  have hr := quint hw ht0 ht
  have hh := h.trans h6
  have e : w + (-1 / 2 - (cA : ℝ)) * w ^ 2 + (1 / 3 + (cB : ℝ)) * w ^ 3 - Real.log (1 + w) =
      -(Real.log (1 + w) - (0 + (-1) ^ 0 * w ^ (0 + 1) / ((0 : ℕ) + 1) +
        (-1) ^ 1 * w ^ (1 + 1) / ((1 : ℕ) + 1) + (-1) ^ 2 * w ^ (2 + 1) / ((2 : ℕ) + 1) +
        (-1) ^ 3 * w ^ (3 + 1) / ((3 : ℕ) + 1) + (-1) ^ 4 * w ^ (4 + 1) / ((4 : ℕ) + 1))) -
      (799 / 10 ^ 9 * w ^ 2 - (w ^ 2) ^ 2 / 4) -
      w * (w ^ 2 * (w ^ 2 / 5 - 670 / 10 ^ 9)) := by
    unfold cA cB; push_cast; ring
  rw [e]
  rw [abs_le] at hq hr hh ⊢
  constructor <;> linarith only [hq.1, hq.2, hr.1, hr.2, hh.1, hh.2,
    show (6406 : ℝ) / 10 ^ 16 + 1 / 2 ^ 47 + 1 / 2 ^ 53 ≤ 65 / 10 ^ 14 by norm_num]

end Mathri.Log.LK
