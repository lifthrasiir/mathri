/-
Facts about `arcosh` behind the binary64 `acosh` (`Mathri.Asinh.F64.AcoshFn`), on real numbers:
each branch's result `v`, before the last rounding, is within `arcosh x/2^54`.

* `arcosh_ge`: `arcosh x ≥ 2^-26` from `x = 1 + 2^-52` up;
* `acosh_mid_real`: `v` near `log(th + tl)`, `th + tl` near `x + √(x² - 1)`, `x ≥ 1 + 2^-52`;
* `acosh_big_real`: `v` near `log x + LH`, `x ≥ 2^25`: `0 ≤ log(2x) - arcosh x ≤ 1/(x + √(x² - 1))²`.
-/
module

public import Mathri.Asinh.F64.Core

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `arcosh x ≥ 2^-26` from `x = 1 + 2^-52` up. -/
theorem arcosh_ge {A : ℝ} (hA : 1 + 1 / 2 ^ 52 ≤ A) : 1 / 2 ^ 26 ≤ Real.arcosh A := by
  -- `q = √(A² - 1) ≥ √(2^-51) ≥ 2^-25·(2/3)`
  have hq : 1 / (3 * 2 ^ 24) ≤ √(A ^ 2 - 1) := by
    refine (Real.le_sqrt' (by norm_num)).2 ?_
    have : A ^ 2 - 1 = (A - 1) ^ 2 + 2 * (A - 1) := by ring
    rw [this]; norm_num
    nlinarith only [hA, sq_nonneg (A - 1)]
  have hT : 1 + 1 / (3 * 2 ^ 24) ≤ A + √(A ^ 2 - 1) := by linarith only [hA, hq]
  have hT0 : 0 < A + √(A ^ 2 - 1) := by linarith only [hT]
  have k := (Mathri.Real.log_bounds hT0).1
  have : 1 / (A + √(A ^ 2 - 1)) ≤ 1 / (1 + 1 / (3 * 2 ^ 24)) :=
    one_div_le_one_div_of_le (by norm_num) hT
  rw [Real.arcosh]
  have e : (1 : ℝ) / 2 ^ 26 ≤ 1 - 1 / (1 + 1 / (3 * 2 ^ 24)) := by norm_num
  linarith only [k, this, e]

/-- **The middle branch**: `log(th + tl)` for `th + tl ≈ x + √(x² - 1)`. -/
theorem acosh_mid_real {A th tl v : ℝ} (hA0 : 1 + 1 / 2 ^ 52 ≤ A) (hth1 : 1 ≤ th)
    (htl : |tl| ≤ th / 2 ^ 48) (ht : |th + tl - (A + √(A ^ 2 - 1))| ≤ (A + √(A ^ 2 - 1)) / 2 ^ 98)
    (hv : |v - Real.log (th + tl)| ≤
      Real.log th * (57 / 50) / 2 ^ 55 + |tl / th| / 2 ^ 46 + 1 / 2 ^ 999) :
    |v - Real.arcosh A| ≤ Real.arcosh A / 2 ^ 54 := by
  have hL := arcosh_ge hA0
  set T := A + √(A ^ 2 - 1) with hTd
  have hq := Real.sqrt_nonneg (A ^ 2 - 1)
  have hT : 1 ≤ T := by linarith only [hA0, hq]
  have hLT : Real.arcosh A = Real.log T := rfl
  rw [hLT] at hL ⊢
  set X := th + tl with hXd
  obtain ⟨x1, x2⟩ := abs_le.1 ht
  have hX : 0 < X := by linarith only [x1, hT]
  have kX : |Real.log X - Real.log T| ≤ 1 / 2 ^ 97 := by
    refine abs_log_sub_le' hX (by linarith only [hT]) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      linarith only [x1, x2, hT]
  have hth0 : 0 < th := by linarith only [hth1]
  obtain ⟨l1, l2⟩ := abs_le.1 htl
  have hε : |tl / th| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hth0, div_le_iff₀ hth0]; linarith only [htl]
  have kth : Real.log th - Real.log X ≤ 1 / 2 ^ 47 := by
    have k := Real.log_le_sub_one_of_pos (div_pos hth0 hX)
    rw [Real.log_div hth0.ne' hX.ne'] at k
    have : th / X - 1 ≤ 1 / 2 ^ 47 := by
      rw [div_sub_one hX.ne', div_le_iff₀ hX]; linarith only [l1, hX, hth1]
    linarith only [k, this]
  obtain ⟨k1, k2⟩ := abs_le.1 kX
  have hlth : Real.log th ≤ (1 + 1 / 2 ^ 19) * Real.log T := by linarith only [kth, k2, hL]
  have := abs_add_le (v - Real.log X) (Real.log X - Real.log T)
  rw [sub_add_sub_cancel] at this
  linarith only [this, hv, kX, hε, hlth, hL]

/-- **The large branch**: `log x + LH` for `x ≥ 2^25`. -/
theorem acosh_big_real {A v LH : ℝ} (hA : 2 ^ 25 ≤ A) (hLH : |LH - Real.log 2| ≤ 1 / 2 ^ 54)
    (hLH0 : 0 ≤ LH) (hLH1 : LH ≤ 7 / 10)
    (hv : |v - (Real.log A + LH)| ≤ |Real.log A| / 2 ^ 63 + 101 / 100 / 2 ^ 52 * |LH| +
      1 / 2 ^ 1000) :
    |v - Real.arcosh A| ≤ Real.arcosh A / 2 ^ 54 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  set q := √(A ^ 2 - 1) with hqd
  have hqS : q ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hA])
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqA : q ≤ A := by nlinarith only [hqS, hq0, hA0]
  -- `q ≥ A - 1`
  have hqA1 : A - 1 ≤ q := by nlinarith only [hqS, hq0, hA]
  have hT : 0 < A + q := by linarith only [hA0, hq0]
  have hLT : Real.arcosh A = Real.log (A + q) := rfl
  -- `0 ≤ log(2A) - log(A + q) ≤ 1/(A + q)² ≤ 1.2·2^-52`
  have e2 : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have d0 : Real.log (A + q) ≤ Real.log (2 * A) := Real.log_le_log hT (by linarith only [hqA])
  have d1 : Real.log (2 * A) - Real.log (A + q) ≤ 6 / 5 / 2 ^ 52 := by
    have k := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < 2 * A) hT)
    rw [Real.log_div (by positivity) hT.ne'] at k
    have : 2 * A / (A + q) - 1 ≤ 6 / 5 / 2 ^ 52 := by
      rw [div_sub_one hT.ne', div_le_iff₀ hT]
      -- `A - q = 1/(A + q)`
      have h1 : (A - q) * (A + q) = 1 := by nlinarith only [hqS]
      have h3 : (1 : ℝ) ≤ 6 / 5 / 2 ^ 52 * (A + q) * (A + q) := by nlinarith only [hA, hqA1]
      nlinarith only [h1, h3, hqA, hq0, hA0, hT]
    linarith only [k, this]
  -- `log A ≥ 25·log 2 > 17`
  have hlA : 17 ≤ Real.log A := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow] at this; push_cast at this
    linarith only [this, Mathri.Real.log2_gt]
  rw [hLT]
  rw [abs_of_nonneg (show 0 ≤ Real.log A by linarith only [hlA]), abs_of_nonneg hLH0] at hv
  obtain ⟨g1, g2⟩ := abs_le.1 hLH
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  rw [abs_le]; constructor <;> linarith only [v1, v2, g1, g2, d0, d1, e2, hlA, hLH1, hLH0]

end Mathri.Asinh
