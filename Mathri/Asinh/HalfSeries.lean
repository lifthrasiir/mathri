/-
`artanh` against a polynomial, for the half-angle kernel (`Mathri.Asinh.HalfReal`): the series to degree 33
(`artanh_series`), and an error of a fit from the Chebyshev coefficients of its difference with the series
(`artanh_fit`), which the kernel of Lean sums (`Mathri.Asinh.Tab.zsmall`). `tools/gen/hyp/synth_half.py` writes the
data.
-/
module

public import Mathri.Asinh.ZPoly
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Asinh

open Mathri.Real Mathri.Asinh.Tab

/-- `(artanh s/s - 1)/s²` to `t^15`, `t = s²`. -/
noncomputable def hSer (t : ℝ) : ℝ := 1 / 3 + t / 5 + t ^ 2 / 7 + t ^ 3 / 9 + t ^ 4 / 11 + t ^ 5 / 13 + t ^ 6 / 15 + t ^ 7 / 17 + t ^ 8 / 19 + t ^ 9 / 21 + t ^ 10 / 23 + t ^ 11 / 25 + t ^ 12 / 27 + t ^ 13 / 29 + t ^ 14 / 31 + t ^ 15 / 33

theorem artanh_series {s : ℝ} (hs : |s| ≤ 2735 / 10000) :
    |s + s * (s * s) * hSer (s * s) - Real.artanh s| ≤ 1 / 2 ^ 62 * |s| := by
  have h0 := abs_nonneg s
  have h1 := Real.abs_log_sub_add_sum_range_le (x := s) (by linarith only [hs]) 34
  have h2 := Real.abs_log_sub_add_sum_range_le (x := -s) (by rw [abs_neg]; linarith only [hs]) 34
  rw [abs_neg] at h2
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hat : Real.artanh s = 1 / 2 * (Real.log (1 + s) - Real.log (1 - s)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [s1], by linarith only [s2]⟩,
      Real.log_div (by linarith only [s1]) (by linarith only [s2])]
  have e1 : Real.log (1 - -s) = Real.log (1 + s) := by ring_nf
  rw [e1] at h2
  set S1 := ∑ i ∈ Finset.range 34, s ^ (i + 1) / ((i : ℝ) + 1)
  set S2 := ∑ i ∈ Finset.range 34, (-s) ^ (i + 1) / ((i : ℝ) + 1)
  have hS : S1 - S2 = 2 * (s + s * (s * s) * hSer (s * s)) := by
    simp only [S1, S2, Finset.sum_range_succ, Finset.sum_range_zero, hSer]
    push_cast
    ring
  have hb : |s| ^ (34 + 1) / (1 - |s|) ≤ 1 / 2 ^ 62 * |s| := by
    rw [div_le_iff₀ (by linarith only [hs]), pow_succ]
    have h3 : |s| ^ 34 ≤ (2735 / 10000) ^ 34 := pow_le_pow_left₀ h0 hs 34
    have h4 := mul_le_mul_of_nonneg_right h3 h0
    have h5 : ((2735 : ℝ) / 10000) ^ 34 ≤ 1 / 2 ^ 62 * (72 / 100) := by norm_num
    have h6 := mul_le_mul_of_nonneg_right h5 h0
    have h7 := mul_le_mul_of_nonneg_left (show 72 / 100 ≤ 1 - |s| by linarith only [hs]) h0
    linarith only [h4, h6, h7]
  have e : s + s * (s * s) * hSer (s * s) - Real.artanh s =
      1 / 2 * (S1 + Real.log (1 - s)) - 1 / 2 * (S2 + Real.log (1 + s)) := by
    rw [hat]; linear_combination -(1 / 2 : ℝ) * hS
  rw [e]
  have := abs_sub (1 / 2 * (S1 + Real.log (1 - s))) (1 / 2 * (S2 + Real.log (1 + s)))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
  linarith only [this, h1, h2, hb]

/-- **An error of a fit** `q`, from the integers `z` over `d`. -/
theorem artanh_fit {q : List ℚ} {z : List ℤ} {d : ℕ} {b : ℤ} (hz : zsmall z b = true)
    (he : ∀ σ : ℝ, pv (sc (1 / d) z) σ = (561 / 2048 * σ) * (561 / 2048 * σ) *
      (pv q ((561 / 2048 * σ) * (561 / 2048 * σ)) - hSer ((561 / 2048 * σ) * (561 / 2048 * σ))))
    {s : ℝ} (hs : |s| ≤ 2735 / 10000) :
    |s + s * (s * s) * pv q (s * s) - Real.artanh s| ≤ ((b : ℝ) / d + 1 / 2 ^ 62) * |s| := by
  have h1 := artanh_series hs
  have h2 := zsmall_spec hz (k := 1 / d) (by positivity) (s := 2048 / 561 * s) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2048 / 561)]; linarith only [hs])
  rw [he, show 561 / 2048 * (2048 / 561 * s) = s by ring] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg s)
  rw [← abs_mul] at h3
  have e : s + s * (s * s) * pv q (s * s) - Real.artanh s =
      s * (s * s * (pv q (s * s) - hSer (s * s))) + (s + s * (s * s) * hSer (s * s) - Real.artanh s) := by
    ring
  rw [e]
  have := abs_add_le (s * (s * s * (pv q (s * s) - hSer (s * s))))
    (s + s * (s * s) * hSer (s * s) - Real.artanh s)
  push_cast at h3
  have e2 : |s| * (1 / (d : ℝ) * b) = (b : ℝ) / d * |s| := by ring
  linarith only [this, h1, h3, e2]

end Mathri.Asinh
