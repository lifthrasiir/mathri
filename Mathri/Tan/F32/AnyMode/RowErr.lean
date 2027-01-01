/-
The error of the cubics of `tan(π(j/128 + r))` (`Mathri.Tan.F32.CR.RowKernel`) in every rounding mode: the same
operations with a unit of `2^-52` in place of `2^-53`.
-/
module

public import Mathri.Tan.F32.CR.RowKernel
public import Mathri.Sin.F32.AnyMode.RowErr

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.Sin.Row (εc)

/-- **The error of one cubic**: `c i` within `εc` of the coefficients, each operation rounded with
error `2^-52` relative and `η` absolute. -/
theorem cub_errM {S C r η : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.02453 ≤ |S|)
    (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ i < 4, |c i - coef S C i| ≤ εc * |coef S C i|) {r2 p q y : ℝ}
    (k2 : |r2 - r * r| ≤ 1 / 2 ^ 52 * |r * r| + η)
    (kp : |p - (c 1 * r + c 0)| ≤ 1 / 2 ^ 52 * |c 1 * r + c 0| + η)
    (kq : |q - (c 3 * r + c 2)| ≤ 1 / 2 ^ 52 * |c 3 * r + c 2| + η)
    (ky : |y - (q * r2 + p)| ≤ 1 / 2 ^ 52 * |q * r2 + p| + η) :
    |y - lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      8.5 / 2 ^ 53 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| + 100 * η := by
  have hφ := phi_half hr
  obtain ⟨hSf, hCf⟩ := Mathri.Sin.Row.parts_le' h1
    (hS.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  have hf1 : |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    nlinarith only [h1, Real.sin_sq_add_cos_sq (Real.pi * r),
      sq_nonneg (S * Real.sin (Real.pi * r) - C * Real.cos (Real.pi * r))]
  have hF := cub_fit (S := S) hr hCf
  obtain ⟨-, hL⟩ := lam_mem hr
  obtain ⟨hL0, -⟩ := lam_mem hr
  have hf0 := abs_nonneg (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))
  have hLF : |lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      1.001 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| := by
    rw [abs_mul, abs_of_pos (by linarith only [hL0] : 0 < lam r)]
    exact mul_le_mul_of_nonneg_right hL hf0
  generalize lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)) = L at *
  generalize |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| = f at *
  have hC3 : 3.1415 * |C * r| ≤ 1.02 * f := by
    refine le_trans ?_ hCf
    rw [show C * (Real.pi * r) = Real.pi * (C * r) by ring, abs_mul Real.pi, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) (abs_nonneg _)
  have m01 : |coef S C 0| + |coef S C 1 * r| ≤ 3.04 * f := by
    simp only [coef]; rw [show Real.pi * C * r = C * (Real.pi * r) by ring]
    linarith only [hSf, hCf]
  have m23 : |coef S C 2| + |coef S C 3 * r| ≤ 8.7 * f := by
    simp only [coef]
    rw [abs_mul dR, show bR * C * r = bR * (C * r) by ring, abs_mul bR]
    have a := mul_le_mul dR_abs hSf (abs_nonneg _) (by norm_num)
    have b := mul_le_mul_of_nonneg_right bR_abs (abs_nonneg (C * r))
    linarith only [a, b, hC3, hf0]
  have R2 : |r * r| ≤ 1.5379e-5 := by
    rw [abs_mul]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e2 : |r2 - r * r| ≤ 1 / 2 ^ 67 + 1 * η := by linarith only [k2, R2]
  have g01 := Mathri.Sin.Row.pairM (hc 0 (by norm_num)) (hc 1 (by norm_num)) m01 kp
  obtain ⟨M23, g23⟩ := Mathri.Sin.Row.pairM' (hc 2 (by norm_num)) (hc 3 (by norm_num)) m23 kq
  simp only [coef] at g01 g23 M23
  have MN : |(bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)| ≤ 1.0011 * f := by
    have a := abs_sub_abs_le_abs_sub ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)) L
    linarith only [a, hF, hLF, hf0]
  have M01 : |Real.pi * C * r + S| ≤ 1.0013 * f := by
    have a := abs_sub ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S))
      ((bR * C * r + dR * S) * (r * r))
    rw [add_sub_cancel_left] at a
    have b := mul_le_mul M23 R2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b
    linarith only [a, b, MN, hf0]
  have g01' : |p - (Real.pi * C * r + S)| ≤ 5.06 / 2 ^ 53 * f + 1 * η := by
    linarith only [g01, M01, hf0]
  have g := Mathri.Sin.Row.stepM (mx := 8.7) (ex := 3.0011 / 2 ^ 53 * 8.7) (hx := 1) (my := 1.5379e-5)
    (ey := 1 / 2 ^ 67) (hy := 1) (ez := 5.06 / 2 ^ 53) (hz := 1) (M := 1.0011)
    hf0 hf1 hη0 hη1 (by norm_num) M23 g23 R2 e2 g01' MN ky
  have t := abs_sub_le y ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)) L
  linarith only [t, g, hF, hf0, hη0]

end Mathri.Tan.Row
