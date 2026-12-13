/-
The approximation error of the binary64 kernels' exact tail. With a table entry `SH + SL ≈ sin a`,
`CH + CL ≈ cos a`, the reduced argument `h + l` and the polynomials `pc ≈ cos h - 1`,
`ps ≈ sin h - h` (within `εc·h²`, `εs·|h|³` plus their roundings, as `d1_cos_poly` and
`d1_sin_poly` give them),

    SH + SL + CH·h + CL·h + SH·pc + CH·ps + CH·l

is within `(2^-59 + εc/6400)·|sin a| + (2^-59 + εs/6400)·|h| + 2^-120` of `sin(a + h + l)`. Each
kernel of `p = 2, 10, 29` bounds its own roundings, and the terms it drops, against this sum.
-/
module

import Mathri.Sin.F64.Kernel
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats

set_option maxHeartbeats 2000000 in
/-- **The exact tail's approximation error**, and the magnitudes the kernels need. -/
theorem d1_approx {S C SH SL CH CL h l pc ps εt εc εs : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60) (hεc0 : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 10) (hεs0 : 0 ≤ εs)
    (hεs1 : εs ≤ 1 / 2 ^ 10)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hpc : |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190) :
    |SH + SL + CH * h + CL * h + SH * pc + CH * ps + CH * l -
        (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      (1 / 2 ^ 59 + εc / 6400) * |S| + (1 / 2 ^ 59 + εs / 6400) * |h| + 1 / 2 ^ 120 ∧
      |SH| ≤ 2 * |S| ∧ |pc| ≤ 1 / 12000 ∧ |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190 := by
  obtain ⟨hΔc, hΔs⟩ := d1_add_small h l
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hXH : h * h = |h| * |h| := (abs_mul_abs_self h).symm
  have hX1 : h * h ≤ 1 / 6400 := by rw [hXH]; nlinarith
  have hPX : |h| * (h * h) ≤ 1 / 6400 * |h| := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX1 hH0
  have hl0 : 0 ≤ |l| := abs_nonneg l
  have hl1 : |l| ≤ 1 / 2 ^ 56 := by linarith
  have hl2 : l ^ 2 ≤ 1 / 2 ^ 56 * |l| := by
    rw [sq, ← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hl1 hl0
  have hhl : |h| * |l| ≤ 1 / 80 * |l| := mul_le_mul_of_nonneg_right hh hl0
  have hhl2 : |h| * l ^ 2 / 2 ≤ 1 / 2 ^ 60 * |l| := by
    have : |h| * l ^ 2 ≤ 1 / 80 * (1 / 2 ^ 56 * |l|) := mul_le_mul hh hl2 (sq_nonneg _) (by norm_num)
    linarith
  have hXl : h ^ 2 / 2 * |l| ≤ 1 / 2 ^ 63 * |h| := by
    have : |h| * |l| ≤ 1 / 80 * (1 / 2 ^ 56) := mul_le_mul hh hl1 hl0 (by norm_num)
    have e : h ^ 2 / 2 * |l| = |h| * (|h| * |l|) / 2 := by rw [← sq_abs]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left this hH0
    linarith
  have hhl2' : |h| * l ^ 2 / 2 ≤ 1 / 2 ^ 63 * |h| := by
    have : l ^ 2 ≤ 1 / 2 ^ 62 := by
      have := mul_le_mul hl1 hl1 hl0 (by norm_num); rw [sq, ← abs_mul_abs_self]; linarith
    have := mul_le_mul_of_nonneg_left this hH0
    linarith
  have hl3' : |l| ^ 3 / 6 ≤ 1 / 2 ^ 168 := by
    have : |l| ^ 3 ≤ (1 / 2 ^ 56) ^ 3 := pow_le_pow_left₀ hl0 hl1 3
    have e : (1 / 2 ^ 56 : ℝ) ^ 3 = 1 / 2 ^ 168 := by norm_num
    linarith
  have hΔc' : |Real.cos (h + l) - Real.cos h| ≤ 1 / 79 * |l| := by linarith
  have hΔs' : |Real.sin (h + l) - Real.sin h - l| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by linarith
  have hA0 : 0 ≤ |S| := abs_nonneg S
  -- `|SH| ≤ 2·|S|`
  have hBA : |SH| ≤ 2 * |S| := by
    have h1 := abs_le_of_sub htS
    have h2 : |SH| ≤ |SH + SL| + |SL| := by
      have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    linarith
  -- the polynomial terms
  have hεcX : εc * (h * h) ≤ εc * (1 / 6400) := mul_le_mul_of_nonneg_left hX1 hεc0
  have hεsP : εs * (|h| * (h * h)) ≤ εs * (1 / 6400 * |h|) := mul_le_mul_of_nonneg_left hPX hεs0
  have hpc1 : |pc| ≤ 1 / 12000 := by
    have : εc * (1 / 6400) ≤ 1 / 2 ^ 10 * (1 / 6400) := mul_le_mul_of_nonneg_right hεc1 (by norm_num)
    linarith
  have hps1 : |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190 := by
    have : εs * (1 / 6400 * |h|) ≤ 1 / 2 ^ 10 * (1 / 6400 * |h|) :=
      mul_le_mul_of_nonneg_right hεs1 (by positivity)
    linarith
  have hpcS : |S * (pc - (Real.cos h - 1))| ≤ (1 / 2 ^ 63 + εc / 6400) * |S| + 1 / 2 ^ 190 := by
    have h1 : |pc - (Real.cos h - 1)| ≤ 1 / 2 ^ 63 + εc / 6400 + 1 / 2 ^ 190 := by linarith
    rw [abs_mul]
    calc |S| * |pc - (Real.cos h - 1)| ≤ |S| * (1 / 2 ^ 63 + εc / 6400 + 1 / 2 ^ 190) :=
          mul_le_mul_of_nonneg_left h1 hA0
      _ = (1 / 2 ^ 63 + εc / 6400) * |S| + |S| * (1 / 2 ^ 190) := by ring
      _ ≤ _ := by
          have : |S| * (1 / 2 ^ 190) ≤ 1 / 2 ^ 190 := mul_le_of_le_one_left (by norm_num) hS
          linarith
  have hps2 : |ps - (Real.sin h - h)| ≤ (1 / 2 ^ 64 + εs / 6400) * |h| + 1 / 2 ^ 190 := by
    have : 1 / 2 ^ 52 * (|h| * (h * h)) ≤ 1 / 2 ^ 52 * (1 / 6400 * |h|) :=
      mul_le_mul_of_nonneg_left hPX (by norm_num)
    have e : (1 / 2 ^ 64 + εs / 6400) * |h| = 1 / 2 ^ 64 * |h| + εs * (1 / 6400 * |h|) := by ring
    rw [e]
    linarith
  -- the terms
  have hS1 : |SH - S| ≤ 1 / 2 ^ 60 * |S| + 1 / 2 ^ 52 * |SH| := by
    have e : SH - S = (SH + SL - S) - SL := by ring
    have : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have hC1 : |CH - C| ≤ 1 / 2 ^ 51 := by
    have e : CH - C = (CH + CL - C) - CL := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  have hT3 : |(SH - S) * pc| ≤ 1 / 12000 * (1 / 2 ^ 60 * |S| + 1 / 2 ^ 52 * |SH|) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hpc1 hS1 (abs_nonneg _) (by norm_num)
  have hT4 : |(CH - C) * ps| ≤ 1 / 2 ^ 51 * (1 / 30000 * |h| + 1 / 2 ^ 190) := by
    rw [abs_mul]; exact mul_le_mul hC1 hps1 (abs_nonneg _) (by norm_num)
  have hT5 : |C * (ps - (Real.sin h - h))| ≤ (1 / 2 ^ 64 + εs / 6400) * |h| + 1 / 2 ^ 190 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hps2
  have hT6 : |(CH - C) * l| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 50 * |h| + 1 / 2 ^ 70) := by
    rw [abs_mul]; exact mul_le_mul hC1 hl (abs_nonneg _) (by norm_num)
  have hT7 : |S * (Real.cos (h + l) - Real.cos h)| ≤ 1 / 2 ^ 62 * |S| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΔc'.trans (by linarith)) hA0
  have hT8 : |C * (Real.sin (h + l) - Real.sin h - l)| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hΔs'
  have hT2 : |(CH + CL - C) * h| ≤ 1 / 2 ^ 60 * |h| := by
    rw [abs_mul]; exact mul_le_mul (htC.trans hεt1) le_rfl hH0 (by norm_num)
  have hεtS : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
  have e : SH + SL + CH * h + CL * h + SH * pc + CH * ps + CH * l -
      (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (SH + SL - S) + (CH + CL - C) * h + ((SH - S) * pc + S * (pc - (Real.cos h - 1))) +
        ((CH - C) * ps + C * (ps - (Real.sin h - h))) + (CH - C) * l -
        S * (Real.cos (h + l) - Real.cos h) - C * (Real.sin (h + l) - Real.sin h - l) := by
    ring
  refine ⟨?_, hBA, hpc1, hps1⟩
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add htS hT2)) ((abs_add_le _ _).trans (add_le_add hT3 hpcS))))
    ((abs_add_le _ _).trans (add_le_add hT4 hT5)))) hT6)) hT7)) hT8) |>.trans ?_
  have hSH : 1 / 12000 * (1 / 2 ^ 52 * |SH|) ≤ 1 / 12000 * (1 / 2 ^ 52 * (2 * |S|)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBA (by norm_num)) (by norm_num)
  have e2 : (1 / 2 ^ 59 + εc / 6400) * |S| + (1 / 2 ^ 59 + εs / 6400) * |h| =
      1 / 2 ^ 59 * |S| + 1 / 2 ^ 59 * |h| + εc / 6400 * |S| + εs / 6400 * |h| := by ring
  have e3 : (1 / 2 ^ 63 + εc / 6400) * |S| = 1 / 2 ^ 63 * |S| + εc / 6400 * |S| := by ring
  have e4 : (1 / 2 ^ 64 + εs / 6400) * |h| = 1 / 2 ^ 64 * |h| + εs / 6400 * |h| := by ring
  rw [e2, e3, e4]
  linarith

end Mathri.Sin
