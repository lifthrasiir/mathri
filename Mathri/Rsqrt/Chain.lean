/-
The error of `1 / √x` computed as a division of `1` by a rounded square root, on reals
(`chain_err`), for any format: the roundings are within `u` relatively, up to `η` absolutely.
Shared by the binary32 and binary64 `_p2` programs of `rsqrt`.
-/
module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Rsqrt

/-- **The two roundings**, on reals: `s` within `u·a + η` of `a > 0` and `d` within `u/s + η` of
`1/s` are within `4u/a` of `1/a`, when `u ≤ 1/64` and `η` is at most half of `u·a` and of
`u/a`. -/
theorem chain_err {a s d u η : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 64) (ha0 : 0 < a)
    (hηa : η ≤ u * a / 2) (hηr : η ≤ u * (1 / a) / 2)
    (hs : |s - a| ≤ u * a + η) (hd : |d - 1 / s| ≤ u * |1 / s| + η) :
    0 < s ∧ |d - 1 / a| ≤ 4 * u * (1 / a) := by
  have hsl : a * (1 - 2 * u) ≤ s := by
    have := (abs_le.1 hs).1
    nlinarith only [this, hηa, ha0, hu0]
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith only [ha0, hu]) hsl
  refine ⟨hs0, ?_⟩
  have hr : 1 / s ≤ 1 / a * (1 + 3 * u) := by
    rw [div_le_iff₀ hs0]
    have h0 : 0 ≤ a * u * (1 - 6 * u) :=
      mul_nonneg (mul_nonneg ha0.le hu0.le) (by linarith only [hu])
    have h1 : a * (1 - 2 * u) * (1 + 3 * u) ≥ a := by nlinarith only [h0]
    calc (1 : ℝ) = 1 / a * a := by field_simp
      _ ≤ 1 / a * (a * (1 - 2 * u) * (1 + 3 * u)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / a * (1 + 3 * u) * (a * (1 - 2 * u)) := by ring
      _ ≤ 1 / a * (1 + 3 * u) * s :=
          mul_le_mul_of_nonneg_left hsl (by positivity)
  have hdiff : |1 / s - 1 / a| ≤ 2 * u * (1 / s) := by
    have hsa : 0 < s * a := mul_pos hs0 ha0
    rw [show 1 / s - 1 / a = (a - s) / (s * a) by field_simp, abs_div, abs_of_pos hsa,
      div_le_iff₀ hsa, abs_sub_comm]
    have hua : 0 < u * a := mul_pos hu0 ha0
    have : |s - a| ≤ 2 * u * a := by linarith only [hs, hηa, hua]
    calc |s - a| ≤ 2 * u * a := this
      _ = 2 * u * (1 / s) * (s * a) := by field_simp
  have hinv : |1 / s| = 1 / s := abs_of_pos (by positivity)
  rw [hinv] at hd
  have h5 : |d - 1 / a| ≤ |d - 1 / s| + |1 / s - 1 / a| := by
    have := abs_add_le (d - 1 / s) (1 / s - 1 / a); rwa [sub_add_sub_cancel] at this
  have h6 : 3 * u * (1 / s) ≤ 3 * u * (1 / a * (1 + 3 * u)) :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  have h7 : (0 : ℝ) < 1 / a := by positivity
  have h8 : u * (1 / a) * u ≤ u * (1 / a) * (1 / 64) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  nlinarith only [h5, hd, hdiff, h6, hηr, h7, h8]

end Mathri.Rsqrt
