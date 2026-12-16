/-
The bound of the FMA-free binary64 `log2_p3` and `log_p3` on real numbers (`Mathri.Log2.lr3n_bound`):
from the errors of its steps, the result is within `2^p` ulp of `log_b x`, through the three cases
`Mathri.Log2.lr3_one_real`, `lr3_far_real` and `lr3_k_real`; at `x = 1` every step is zero.
`Mathri.Log2.F64.P3.NoFma.Core` supplies the steps.
-/
module

public import Mathri.F64.EFT
public import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.P3.NoFma.Err
import Mathri.Log2.F64.NoFma.PnErr
import Mathri.Log2.F64.PnErr
import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F64

set_option exponentiation.threshold 2000

/-- A rounding within `u·|v| + 2^-1075` is within `u·|v| + 2^-190`. -/
private theorem weak190 {x X : ℝ} (h : |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 1075) :
    |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 190 :=
  h.trans (by have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 190 := by norm_num
              linarith only [this])

/-- **The bound, on real numbers.** `z·2^k = X` with `z` on the grid in `[0.7, 1.41]`, the table
entry `r`, `t`, the steps `w`, `w2`, `q`, `m = w2·q`, the tail `a` (with the error `Es` of
`k·C + T`) and `y = m + a` within the errors of their roundings: `y` is within `2^p` ulp of
`Y = log X / L`. -/
theorem lr3n_bound {L Lu X z r t ws w w2 q Q m y a Es c c0 φ : ℝ} {k : ℤ} {p : ℕ}
    (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 1) (hLu : L ≤ Lu)
    (hzx : z * 2 ^ k = X) (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100) (hgz : OnGrid z)
    (hr0 : 0 < r) (hwsd : ws = z * r - 1) (hwsb : |ws| ≤ 1 / 256)
    (hone : r = 1 → t = 0 ∧ |z - 1| ≤ 1 / 380)
    (hother : r ≠ 1 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 385 ∨ 1 + 1 / 385 ≤ z))
    (htb : |t| ≤ 52 / 100) (hlam : |t - (-Real.log r / L)| ≤ |t| / 2 ^ 53 + 1 / 2 ^ 94)
    (hCb : |c - Real.log 2 / L| ≤ 1 / 2 ^ 55) (hc0r : |c0| ≤ 3 / 2)
    (ew : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71) (hwb : |w| ≤ 1 / 255)
    (hone' : r = 1 → w = z - 1)
    (ew2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + 1 / 2 ^ 1075)
    (eq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (em : |m - w2 * q| ≤ 1 / 2 ^ 53 * |w2 * q| + 1 / 2 ^ 1075) (hm0 : w = 0 → m = 0)
    (ey : |y - (m + a)| ≤ 1 / 2 ^ 53 * |m + a| + 1 / 2 ^ 1075) (hEs0 : (k : ℝ) = 0 → Es = 0)
    (hEs : Es ≤ 1 / 2 ^ 53 * |(k : ℝ) * c + t| + |(k : ℝ)| / 2 ^ 70 + 1 / 2 ^ 190)
    (ha : |a - (w * c0 + ((k : ℝ) * c + t))| ≤ (1 + 1 / 2 ^ 53) * Es +
      1 / 2 ^ 53 * |w * c0 + ((k : ℝ) * c + t)| + |w| / 2 ^ 70 + |(k : ℝ)| / 2 ^ 75 +
      2 / 2 ^ 53 * |m| + 4 * (1 / 2 ^ 190))
    (hy0 : w = 0 → k = 0 → t = 0 → m = 0 → y = 0)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1 / 2 ^ 20)
    (hP : |w * (c0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|)
    (hacc : 71 / 10 / 2 ^ 53 + 151 / 100 * φ * Lu ≤ 2 ^ p / 2 ^ 53) :
    |y - Real.log X / L| ≤ 2 ^ (p : ℤ) * ulp (Real.log X / L) := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hdec := lq_decomp (L := L) hz0 hr0 (k := k) hzx
  set Y := Real.log X / L with hYd
  rw [← hwsd] at hdec
  have hlz := abs_log_le hz7 hz141
  have hlx : Real.log X = k * Real.log 2 + Real.log z := by
    rw [← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]; ring
  have hl2 := Real.log_two_gt_d9
  have hYG : |Y| = |Real.log X| / L := by rw [hYd, abs_div, abs_of_pos hL0]
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 190 := by norm_num
  have hη : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 100 := by norm_num
  have ew2' := weak190 ew2
  have em' := weak190 em
  have ey' := weak190 ey
  have hM := lrn_m hη0 ew2' eq hQ em'
  -- the bound on real numbers, in each case
  have hR : |y - Y| ≤ 7 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * (1 / 2 ^ 190) ∧
      (Y ≠ 0 → 1 / 2 ^ 60 ≤ |Y|) ∧ (Y = 0 → y = 0) := by
    by_cases hk0 : k = 0
    · have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
      have hxz : X = z := by rw [← hzx, hk0]; simp
      have hYz : Y = Real.log z / L := by rw [hYd, hxz]
      rw [hEs0 hk0', hk0', zero_mul, zero_add, abs_zero, zero_div, mul_zero, add_zero, zero_add] at ha
      by_cases hr1 : r = 1
      · -- near `1`
        obtain ⟨ht0, hz380⟩ := hone hr1
        have hwz : w = z - 1 := hone' hr1
        have hYw : Y = Real.log (1 + w) / L := by rw [hYz, hwz]; ring_nf
        have hw380 : |w| ≤ 1 / 380 := by rw [hwz]; exact hz380
        rw [ht0, add_zero] at ha
        refine ⟨lr3_one_real (M := |m|) hη0 hL1 hL2 hYw hw380 hc0r ew2' eq hQ ha hM em'
          ey' hφ0 hP, ?_, ?_⟩
        · intro hY0
          have hw0 : w ≠ 0 := fun h => hY0 (by rw [hYw, h]; simp)
          have hz1 : z ≠ 1 := fun h => hw0 (by rw [hwz, h, sub_self])
          have h53 : 1 / 2 ^ 53 ≤ |z - 1| := near1_grid hgz (by linarith only [hz7]) hz1
          have := abs_log_one_add_ge380 hw380
          rw [← hwz] at h53
          rw [hYw, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
          nlinarith only [this, h53, hL2, hL0]
        · intro hY0
          have hl0 : Real.log (1 + w) = 0 := by
            rw [hYw, div_eq_zero_iff] at hY0
            exact hY0.resolve_right hL0.ne'
          have hpos : 0 < 1 + w := by
            have := (abs_le.1 hw380).1; linarith only [this]
          have hvw : w = 0 := by
            rcases Real.log_eq_zero.1 hl0 with h | h | h
            · linarith only [h, hpos]
            · linarith only [h]
            · linarith only [h, hpos]
          exact hy0 hvw hk0 ht0 (hm0 hvw)
      · -- off `1`
        obtain ⟨hws256, hfar⟩ := hother hr1
        have hlz386 : 1 / 386 ≤ |Real.log z| := by
          obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hz0
          rcases hfar with h | h
          · rw [abs_of_neg (by linarith only [l2, h])]; linarith only [l2, h]
          · have : 1 / z ≤ 385 / 386 := by rw [div_le_iff₀ hz0]; linarith only [h]
            rw [abs_of_pos (by linarith only [l1, this])]
            linarith only [l1, this]
        have hLY : L * |Y| = |Real.log z| := by
          rw [hYz, abs_div, abs_of_pos hL0]; field_simp
        have hY' : Y = -Real.log r / L + Real.log (1 + ws) / L := by rw [hdec, hk0']; ring
        have hYm : 1 / 386 ≤ |Y| := by
          have : |Real.log z| ≤ |Y| := by rw [← hLY]; exact mul_le_of_le_one_left (abs_nonneg _) hL2
          linarith only [this, hlz386]
        refine ⟨lr3_far_real (T := t) (lam := -Real.log r / L) (M := |m|) hη0 hL1 hL2 hY'
          (by rw [hLY]; exact hlz386) ew hwb hws256 hlam ew2' eq hQ ha hM em' ey' hφ0 hφ1 hP,
          fun _ => by linarith only [hYm], fun hY0 => ?_⟩
        rw [hY0, abs_zero] at hYm; norm_num at hYm
    · -- `k ≠ 0`
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2),
        ← hlx] at h
      have hm := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg (k : ℝ))
      have hG : 26 / 100 * |(k : ℝ)| ≤ |Y| := by
        rw [hYG, le_div_iff₀ hL0]
        have : 26 / 100 * |(k : ℝ)| * L ≤ 26 / 100 * |(k : ℝ)| :=
          mul_le_of_le_one_right (by positivity) hL2
        linarith only [h, hm, hk1, hlz, this]
      have hY' : Y = (k : ℝ) * (Real.log 2 / L) + -Real.log r / L + Real.log (1 + ws) / L :=
        hdec
      have hG1 : 26 / 100 ≤ |Y| := by linarith only [hG, hk1]
      refine ⟨lr3_k_real (C := c) (M := |m|) hη0 hη hL1 hY' hk1 hG ew hwb
        (hwsb.trans (by norm_num)) hlam htb hCb hc0r hEs ew2' eq hQ ha hM em' ey' hφ0 hP,
        fun _ => by linarith only [hG1], fun hY0 => ?_⟩
      rw [hY0, abs_zero] at hG1; norm_num at hG1
  obtain ⟨hR1, hYm, hY0⟩ := hR
  -- `2^p` ulp
  have hpz : (2 : ℝ) ^ (p : ℤ) = 2 ^ p := zpow_natCast 2 p
  rw [hpz]
  by_cases hYz : Y = 0
  · rw [hYz, hY0 hYz, sub_zero, abs_zero]
    obtain ⟨cc, -, hu, -⟩ := ulp_spec (0 : ℝ)
    rw [hu]; positivity
  · have hYm' := hYm hYz
    have hul := ulp_ge Y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hul
    have hη10 : 16 * (1 / 2 ^ 190 : ℝ) ≤ 1 / 10 / 2 ^ 53 * |Y| := by
      have : (16 : ℝ) * (1 / 2 ^ 190) ≤ 1 / 10 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num
      linarith only [this, hYm']
    have hG0 := abs_nonneg Y
    have hφL : φ * (L * |Y|) ≤ φ * Lu * |Y| := by
      have := mul_le_mul_of_nonneg_right hLu hG0
      have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
    have htot : |y - Y| ≤ 2 ^ p / 2 ^ 53 * |Y| := by
      have := mul_le_mul_of_nonneg_right hacc hG0
      have e : (71 / 10 / 2 ^ 53 + 151 / 100 * φ * Lu) * |Y| =
          71 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * Lu * |Y|) := by ring
      linarith only [hR1, hη10, hφL, this, e, hG0]
    have hp0 : (0 : ℝ) ≤ 2 ^ p := by positivity
    have := mul_le_mul_of_nonneg_left hul hp0
    have e : (2 : ℝ) ^ p / 2 ^ 53 * |Y| = 2 ^ p * (1 / 2 ^ 53 * |Y|) := by ring
    linarith only [htot, this, e]

end Mathri.Log2
