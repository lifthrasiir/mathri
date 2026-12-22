/-
The product by `1/π` of a binary64 result within `2^p` ulp of `T` (`pn_mulpi`): `RN(y·RN(1/π))` is
within `2^(p+1)` ulp of `T/π`, for `2 ≤ p ≤ 40` and `0 < T ≤ 4` (subnormal results included). It turns the cores of the
`atan`, `asin` and `acos` pN programs into those of `atanpi`, `asinpi` and `acospi`.

`ulp T ≤ 4·ulp (T/π)` (`ulp_le_four`: `T/π ≥ T/4`) is what keeps the cost at one power of two.
-/
module

public import Mathri.F64.EFT
public import Mathri.Atanpi.F64.Fn
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.MulReal
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

/-- `ulp T ≤ 4·ulp f` for `T > 0` and `f ≥ T/4`. -/
theorem ulp_le_four {T f : ℝ} (hT : 0 < T) (hf : T / 4 ≤ f) : ulp T ≤ 4 * ulp f := by
  obtain ⟨c, hc0, hc, -, hE⟩ := ulp_spec T
  obtain ⟨d, hd0, hd, -, -⟩ := ulp_spec f
  have hg : (2 : ℝ) ^ (c - 2) ≤ 2 ^ d := by
    by_cases hs : c ≤ -1072
    · exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · have hlow : (2 : ℝ) ^ (c + 52) ≤ T := by
        by_contra hlt
        have h1 := ulp_le_of_lt hT.ne' (by omega : (-1021 : ℤ) ≤ c + 52)
          (by rw [abs_of_pos hT]; exact not_le.1 hlt)
        rw [hc, show c + 52 - 53 = c - 1 by ring] at h1
        have h2 : (2 : ℝ) ^ (c - 1) < 2 ^ c := zpow_lt_zpow_right₀ (by norm_num) (by omega)
        linarith only [h1, h2]
      have hff : (2 : ℝ) ^ (c + 50) ≤ |f| := by
        have : (2 : ℝ) ^ (c + 50) = 2 ^ (c + 52) / 4 := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num; ring
        rw [this]
        exact (le_abs_self f).trans' (by linarith only [hlow, hf])
      have h3 := ulp_ge_pow hff
      rw [show c + 50 - 52 = c - 2 by ring, hd] at h3
      exact h3
  have e : (2 : ℝ) ^ c = 4 * 2 ^ (c - 2) := by
    rw [show c = (c - 2) + 2 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring_nf
  rw [hc, e, hd]; linarith only [hg]

/-- `ulp T ≤ 2^-50` for `0 < T < 8`. -/
theorem ulp_le_small {T : ℝ} (hT : 0 < T) (h8 : T < 8) : ulp T ≤ 1 / 2 ^ 50 := by
  have := ulp_le_of_lt hT.ne' (by norm_num : (-1021 : ℤ) ≤ 3) (E := 3)
    (by rw [abs_of_pos hT]; norm_num; exact h8)
  refine this.trans (le_of_eq ?_); norm_num

/-- Rounding a real `z` within `2^52` ulp of `f`: within `2` ulp of `z`. -/
theorem pn_round_two {z f : ℝ} (h : |z - f| ≤ 2 ^ 52 * ulp f) :
    |Model.roundAt fmt z - z| ≤ 2 * ulp f := by
  by_cases hz : z = 0
  · rw [hz, roundAt_of_onGrid onGrid_zero]
    obtain ⟨c, -, hu, -⟩ := ulp_spec f
    rw [hu]; simp only [sub_self, abs_zero]; have := two_zpow_pos c; linarith only [this]
  obtain ⟨c, hc, hu, hs, -⟩ := ulp_spec f
  have hzf : |z| < 2 ^ (c + 54) := by
    have h1 : |z| ≤ |f| + |z - f| := by
      have := abs_sub_abs_le_abs_sub z f; linarith only [this]
    have h2 : (2 : ℝ) ^ (c + 54) = 4 * 2 ^ (c + 52) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h3 : (2 : ℝ) ^ (c + 53) = 2 * 2 ^ (c + 52) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have h4 : (2 : ℝ) ^ 52 * 2 ^ c = 2 ^ (c + 52) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
    have := two_zpow_pos (c + 52)
    rw [hu] at h
    linarith only [h1, h, hs, h2, h3, h4, this]
  have hv := ulp_le_of_lt hz (by omega : (-1021 : ℤ) ≤ c + 54) hzf
  have e : (2 : ℝ) ^ (c + 54 - 53) = 2 * 2 ^ c := by
    rw [show c + 54 - 53 = c + 1 by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hf := faithful (z := z) (s := z) (by
    obtain ⟨d, -, hd, -⟩ := ulp_spec z
    rw [sub_self, abs_zero, hd]; have := two_zpow_pos d; linarith only [this])
  rw [e] at hv
  rw [hu] at *
  linarith only [hf, hv]

/-- **The product by `1/π`**: `y` within `2^p` ulp of `T` gives `RN(y·IPh)` within `2^(p+1)` ulp
of `T/π`, for `0 < T ≤ 4` and `2 ≤ p ≤ 40`. -/
theorem pn_mulpi {y : Binary64} {T : ℝ} {p : ℤ} (hp2 : 2 ≤ p) (hp40 : p ≤ 40) (fy : Fin64 y)
    (hT : 0 < T) (hT1 : T ≤ 4) (h : |val y - T| ≤ 2 ^ p * ulp T) :
    Fin64 (y * d64 wIPh) ∧ |val (y * d64 wIPh) - T / π| ≤ 2 ^ (p + 1) * ulp (T / π) := by
  obtain ⟨fq, vq⟩ := ipH_word
  have hpi3 := pi_gt_three
  have hpi4 := pi_lt_d2
  have hp : 0 < π := pi_pos
  set f := T / π with hfd
  have hf0 : 0 < f := by positivity
  have hTf : T = f * π := by rw [hfd]; field_simp
  have hTf4 : T / 4 ≤ f := by
    rw [hTf]; nlinarith only [hf0, hpi4]
  have hTf' : T ≤ 3.15 * f := by rw [hTf]; nlinarith only [hf0, hpi4]
  have hU4 := ulp_le_four hT hTf4
  have hUs := ulp_le_small hT (by linarith only [hT1])
  set U := ulp T with hUd
  set V := ulp f with hVd
  have hVf : 2 ^ (-53 : ℤ) * |f| ≤ V := ulp_ge f
  rw [abs_of_pos hf0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hVf
  have hP4 : (4 : ℝ) ≤ 2 ^ p := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp2
    rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this
  have hP40 : (2 : ℝ) ^ p ≤ 2 ^ (40 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp40
  have hP0 : (0 : ℝ) ≤ 2 ^ p := by positivity
  have e1 : (2 : ℝ) ^ (p + 1) = 2 * 2 ^ p := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  have hU0 : 0 ≤ U := by
    have := ulp_ge T
    rw [abs_of_pos hT] at this
    have h2 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * T := by positivity
    linarith only [this, h2]
  have hV0 : 0 ≤ V := by
    have : 0 ≤ 1 / (2 : ℝ) ^ 53 * f := by positivity
    linarith only [hVf, this]
  have hPU : 2 ^ p * U ≤ 2 ^ p * (4 * V) := mul_le_mul_of_nonneg_left hU4 hP0
  have hPU2 : 2 ^ p * U ≤ 2 ^ (40 : ℤ) * (1 / 2 ^ 50) := mul_le_mul hP40 hUs hU0 (by positivity)
  have hq0 : 0 < val (d64 wIPh) := by rw [vq]; positivity
  have hq1 : val (d64 wIPh) ≤ 31831 / 100000 := by rw [vq]; norm_num
  have hqd : |val (d64 wIPh) - 1 / π| ≤ 1 / 2 ^ 55 := by
    obtain ⟨h1, -, -⟩ := ip_close
    rw [vq]
    have := abs_le.1 h1
    rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith only [this]
  have hy : |val y| ≤ 5 := by
    have h3 : (0 : ℝ) ≤ 2 ^ p * U := by positivity
    have h2 : (2 : ℝ) ^ (40 : ℤ) * (1 / 2 ^ 50) ≤ 1 := by norm_num
    rw [abs_le] at h ⊢
    constructor <;> linarith only [h.1, h.2, hPU2, h2, hT1, hT, h3]
  obtain ⟨fm, vm⟩ := mul_ok fy fq (by
    rw [abs_mul, vq, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 2 ^ 54)]
    have := mul_le_mul_of_nonneg_right hy (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 2 ^ 54)
    refine this.trans ?_; norm_num)
  refine ⟨fm, ?_⟩
  rw [vm, e1]
  set z := val y * val (d64 wIPh) with hz
  have hB : |z - f| ≤ 31831 / 100000 * (2 ^ p * U) + T / 2 ^ 55 := by
    have e : z - f = (val y - T) * val (d64 wIPh) + T * (val (d64 wIPh) - 1 / π) := by
      rw [hz, hfd]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hq0]
      calc |val y - T| * val (d64 wIPh) ≤ (2 ^ p * U) * (31831 / 100000) :=
            mul_le_mul h hq1 hq0.le (by positivity)
        _ = _ := by ring
    · rw [abs_mul, abs_of_pos hT]
      calc T * |val (d64 wIPh) - 1 / π| ≤ T * (1 / 2 ^ 55) := mul_le_mul_of_nonneg_left hqd hT.le
        _ = _ := by ring
  have hPV : 4 * V ≤ 2 ^ p * V := mul_le_mul_of_nonneg_right hP4 hV0
  have hPV' : 2 ^ p * V ≤ 2 ^ (40 : ℤ) * V := mul_le_mul_of_nonneg_right hP40 hV0
  have hT55 : T / 2 ^ 55 ≤ 0.7875 * V := by
    have h1 : T / 2 ^ 55 ≤ 3.15 * f / 2 ^ 55 := div_le_div_of_nonneg_right hTf' (by norm_num)
    have h2 : 3.15 * f / 2 ^ 55 = 0.7875 * (1 / 2 ^ 53 * f) := by ring
    have h3 := mul_le_mul_of_nonneg_left hVf (by norm_num : (0 : ℝ) ≤ 0.7875)
    linarith only [h1, h2, h3]
  have e4 : 2 ^ p * (4 * V) = 4 * (2 ^ p * V) := by ring
  have hB52 : |z - f| ≤ 2 ^ 52 * V := by
    have h40 : (2 : ℝ) ^ (40 : ℤ) * V ≤ 2 ^ 52 * V :=
      mul_le_mul_of_nonneg_right (by norm_num) hV0
    have k : (0 : ℝ) ≤ 2 ^ (40 : ℤ) * V := by positivity
    nlinarith only [hB, hPU, e4, hPV', hT55, h40, hV0, k]
  have hr := pn_round_two hB52
  have s := abs_add_le (Model.roundAt fmt z - z) (z - f)
  rw [show Model.roundAt fmt z - z + (z - f) = Model.roundAt fmt z - f by ring] at s
  nlinarith only [s, hr, hB, hPU, e4, hT55, hPV, hV0]

end Mathri.Atanpi
