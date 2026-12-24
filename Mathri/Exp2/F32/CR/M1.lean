/-
From the kernel of `Mathri.FastM.tail7_spec` to a relative error of `e^t - 1` (docs/expm1f.md):
`m1_finish` adds the reduction's error and turns the bound into a relative one, with
`e^t ≤ (1 + 1/|t|)·|e^t - 1|` (`exp_le_expm1`): the start of the fast path bounds `1/|t|`.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.FastM

set_option exponentiation.threshold 2000

/-! ## Relative to `|e^t - 1|` -/

theorem exp_le_expm1 {t : ℝ} (ht : t ≠ 0) : Real.exp t ≤ (1 + 1 / |t|) * |Real.exp t - 1| := by
  rcases ht.lt_or_gt with h | h
  · have h1 : Real.exp t < 1 := by simpa using Real.exp_lt_exp.2 h
    rw [abs_of_neg h, abs_of_neg (by linarith only [h1])]
    have h2 := Real.add_one_le_exp (-t)
    have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
    rw [h3] at h4
    have h5 : Real.exp t * -t ≤ 1 - Real.exp t := by linarith only [h4]
    have h6 : Real.exp t ≤ 1 / -t * (1 - Real.exp t) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith only [h])]; exact h5
    linarith only [h6, h1]
  · have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.2 h
    rw [abs_of_pos h, abs_of_pos (by linarith only [h1])]
    have h2 := Real.add_one_le_exp t
    have h6 : 1 ≤ 1 / t * (Real.exp t - 1) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h]; linarith only [h2]
    linarith only [h6]

/-- **The bound against `|e^t - 1|`**: the kernel's error, the reduction's `D·2^-52` in the exponent, and
`e^t/|e^t - 1| ≤ M`. -/
theorem m1_finish {X y t t' D M B : ℝ} (hX : 0 < X) (hXt : X * Real.exp t' = Real.exp B)
    (hD0 : 0 ≤ D) (hD : D ≤ 100) (ht' : |t'| ≤ 1 / 180) (ht : |t - t'| ≤ D / 2 ^ 52)
    (hM : Real.exp B ≤ M * |Real.exp B - 1|)
    (hy : |y - (X * Real.exp t - 1)| ≤
      1 / 2 ^ 52 * (2001 / 1000 * |X * Real.exp t - 1| + 445 / 10000 * X)) :
    |y - (Real.exp B - 1)| ≤
      1 / 2 ^ 52 * (2002 / 1000 + (449 / 10000 + 1001 / 1000 * D) * M) * |Real.exp B - 1| := by
  have hG : 0 < Real.exp B := Real.exp_pos _
  set G := Real.exp B with hGd
  have h4 : |Real.exp (t - t') - 1| ≤ (D + 1 / 10000) / 2 ^ 52 := by
    have hdu : D / 2 ^ 52 ≤ 100 / 2 ^ 52 := div_le_div_of_nonneg_right hD (by positivity)
    have h1 := Real.norm_exp_sub_one_sub_id_le (x := t - t') (ht.trans (hdu.trans (by norm_num)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h1
    have h2 : (t - t') ^ 2 ≤ (100 / 2 ^ 52) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht.trans hdu) 2
    have h3 := abs_add_le (Real.exp (t - t') - 1 - (t - t')) (t - t')
    rw [sub_add_cancel] at h3
    have n : (100 / 2 ^ 52 : ℝ) ^ 2 ≤ 1 / 10000 / 2 ^ 52 := by norm_num
    linarith only [h1, h2, h3, ht, n]
  have e : X * Real.exp t = G * Real.exp (t - t') := by
    rw [← hXt, mul_assoc, ← Real.exp_add]; congr 2; ring
  have h5 : |X * Real.exp t - G| ≤ (D + 1 / 10000) / 2 ^ 52 * G := by
    rw [e, show G * Real.exp (t - t') - G = (Real.exp (t - t') - 1) * G by ring, abs_mul,
      abs_of_pos hG]
    exact mul_le_mul_of_nonneg_right h4 hG.le
  -- `X ≤ 1.0057·G`
  have h6 : X ≤ 10057 / 10000 * G := by
    have h7 := Real.add_one_le_exp t'
    have h8 := (abs_le.1 ht').1
    have h9 : X * (179 / 180) ≤ G := by
      rw [← hXt]; exact mul_le_mul_of_nonneg_left (by linarith only [h7, h8]) hX.le
    linarith only [h9, hX]
  have h7 : |X * Real.exp t - 1| ≤ |G - 1| + (D + 1 / 10000) / 2 ^ 52 * G := by
    have e2 : X * Real.exp t - 1 = (G - 1) + (X * Real.exp t - G) := by ring
    rw [e2]; exact (abs_add_le _ _).trans (by linarith only [h5])
  have e3 : y - (G - 1) = (y - (X * Real.exp t - 1)) + (X * Real.exp t - G) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have hDG : 0 ≤ D * G := mul_nonneg hD0 hG.le
  have hc : 0 ≤ (449 / 10000 + 1001 / 1000 * D) := by positivity
  have h8 := mul_le_mul_of_nonneg_left hM hc
  have hY := abs_nonneg (G - 1)
  have e4 : 1 / 2 ^ 52 * (2002 / 1000 + (449 / 10000 + 1001 / 1000 * D) * M) * |G - 1| =
      1 / 2 ^ 52 * (2002 / 1000 * |G - 1|) +
        1 / 2 ^ 52 * ((449 / 10000 + 1001 / 1000 * D) * (M * |G - 1|)) := by ring
  rw [e4]
  have h9 : 1 / 2 ^ 52 * ((449 / 10000 + 1001 / 1000 * D) * G) ≤
      1 / 2 ^ 52 * ((449 / 10000 + 1001 / 1000 * D) * (M * |G - 1|)) :=
    mul_le_mul_of_nonneg_left h8 (by positivity)
  refine le_trans ?_ (add_le_add_right h9 _)
  have e5 : (D + 1 / 10000) / 2 ^ 52 * G = 1 / 2 ^ 52 * (D * G) + 1 / 2 ^ 52 * (1 / 10000 * G) := by
    ring
  rw [e5] at h5 h7
  linarith only [hy, h5, h6, h7, hDG, hG, hY]

end Mathri.FastM
