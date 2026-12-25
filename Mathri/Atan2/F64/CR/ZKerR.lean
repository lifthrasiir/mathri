/-
The sum of the two-stage binary64 `atan2` and `atan2pi` on real numbers (`kq_sum`). The result is
`f = f0 + κ·arctan H`, `f0` the angles of the quadrant and of the table point over `1/κ`, `κ = 1` or
`1/π`; the program has `fh ≈ f0`, `ph ≈ κ·H`, `s + e = fh + ph`, `c = T·P ≈ κ·(arctan zh - zh)`, the
small terms `x1 ≈ f0 - fh + κ·H - ph`, and `L = RN(RN(c + x1) + e)`: `s + L` is within `1.9·2^-64·|f|`
of `f`.
-/
module

public import Mathri.F64.Err
import Mathri.Atan.F64.CR.XKerR
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan

set_option exponentiation.threshold 2000

/-- The perturbation of `arctan z - z` (`Mathri.Atan.kx_atan_pert` on a wider range). -/
private theorem kq_pert {z H : ℝ} (hz : |z| ≤ 1 / 127) (hH : |H| ≤ 1 / 128)
    (hzH : |z - H| ≤ 1 / 2 ^ 40) :
    |Real.arctan z - Real.arctan H - (z - H)| ≤ |z - H| * (101 / 100 / 2 ^ 14) := by
  have hp : |z * H| ≤ 1 / 127 * (1 / 128) := pm hz hH
  have hp' := abs_le.1 hp
  have hD : 0 < 1 + z * H := by linarith only [hp'.1]
  rw [Mathri.Real.arctan_sub_eq (by linarith only [hp'.1])]
  set d := (z - H) / (1 + z * H) with hd
  have hda : |d| ≤ |z - H| * (16256 / 16255) := by
    rw [hd, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := abs_nonneg (z - H)
    nlinarith only [this, hp'.1]
  have hd1 : |d| < 1 := by linarith only [hda, hzH, abs_nonneg (z - H)]
  have hs := Mathri.Real.atan_series_err hd1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at hs
  have hd2 : d ^ 2 ≤ 1 / 2 ^ 78 := by
    have h0 := abs_nonneg d
    have : |d| ≤ 1 / 2 ^ 39 := by linarith only [hda, hzH, abs_nonneg (z - H)]
    rw [← sq_abs]; nlinarith only [this, h0]
  have hs' : |Real.arctan d - d| ≤ |d| / 2 ^ 77 := by
    refine hs.trans ?_
    rw [div_le_div_iff₀ (by nlinarith only [hd2]) (by positivity)]
    have h0 := abs_nonneg d
    have := mul_le_mul_of_nonneg_left hd2 h0
    nlinarith only [this, h0, hd2]
  -- `d - (z - H) = -(z - H)·z·H/(1 + z·H)`
  have he : |d - (z - H)| ≤ |z - H| * (1 / 16255) := by
    rw [show d - (z - H) = -((z - H) * (z * H) / (1 + z * H)) by rw [hd]; field_simp; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos hD, div_le_iff₀ hD]
    have h0 := abs_nonneg (z - H)
    have := mul_le_mul_of_nonneg_left hp h0
    nlinarith only [this, h0, hp'.1]
  rw [show Real.arctan d - (z - H) = (Real.arctan d - d) + (d - (z - H)) by ring]
  refine (abs_add_le _ _).trans ?_
  have h0 := abs_nonneg (z - H)
  linarith only [hs', he, hda, h0]

/-- **The error of the sum**, on real numbers. -/
theorem kq_sum {κ F H zh c f0 fh ph x1 e s L1 L : ℝ} (hκ0 : 3 / 10 ≤ κ) (hκ1 : κ ≤ 1)
    (hF : 1 / 2 ^ 100 ≤ F) (hHF : κ * |H| ≤ 101 / 100 * F) (hH1 : |H| ≤ 1 / 128)
    (hz : |zh - H| ≤ |H| / 2 ^ 51 + 1 / 2 ^ 390)
    (hc : |c - κ * (Real.arctan zh - zh)| ≤ |zh| * (zh * zh) / 2 ^ 52 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |zh| * (zh * zh) * (3335 / 10000) + 1 / 2 ^ 190)
    (hs : s + e = fh + ph) (he : |e| ≤ F / 2 ^ 40)
    (hx : |x1 - (f0 - fh + κ * H - ph)| ≤ F / 2 ^ 69) (hxs : |x1| ≤ F / 2 ^ 40)
    
    (e2 : |L1 - (c + x1)| ≤ 1 / 2 ^ 53 * |c + x1| + 1.001 / 2 ^ 53 * |c| + 1 / 2 ^ 200) (e3 : |L - (L1 + e)| ≤ u * |L1 + e| + η) :
    |s + L - (f0 + κ * Real.arctan H)| ≤ 19 / 10 / 2 ^ 64 * F ∧ |L| ≤ F / 2 ^ 8 := by
  replace e3 := weaken_η e3
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hHa := abs_nonneg H
  have hHF' : |H| ≤ 34 / 10 * F := by
    have := mul_le_mul_of_nonneg_right hκ0 hHa; linarith only [this, hHF, hF0]
  have hzb := abs_le_of_sub hz
  have hz1 : |zh| ≤ 1 / 127 := by linarith only [hzb, hH1]
  have hzF : |zh| ≤ 341 / 100 * F := by linarith only [hzb, hHF', hF]
  have hz0 := abs_nonneg zh
  have hzz : zh * zh ≤ 1 / 127 * (1 / 127) := by
    rw [← abs_mul_abs_self]; exact mul_le_mul hz1 hz1 hz0 (by norm_num)
  have hz3 : |zh| * (zh * zh) ≤ F * (2115 / 10000000) := by
    have k := mul_le_mul_of_nonneg_left hzz hz0
    linarith only [k, hzF, hF0]
  have hcF : |c| ≤ F * (706 / 10000000) := by linarith only [hcb, hz3, hF]
  have ka := abs_add_le c x1
  have kb := abs_add_le L1 e
  have hL1 : |L1| ≤ F * (707 / 10000000) := by
    have := abs_le_of_sub e2; linarith only [this, ka, hcF, hxs, hF]
  have hL : |L| ≤ F * (708 / 10000000) := by
    have := abs_le_of_sub e3; linarith only [this, kb, hL1, he, hF]
  refine ⟨?_, by linarith only [hL, hF0]⟩
  have hX := kq_pert hz1 hH1 (show |zh - H| ≤ 1 / 2 ^ 40 by linarith only [hz, hH1])
  have hX' : |κ * (Real.arctan zh - Real.arctan H - (zh - H))| ≤ F * (1022 / 1000) / 2 ^ 65 := by
    have hκa : |κ| = κ := abs_of_pos (by linarith only [hκ0])
    rw [abs_mul, hκa]
    have k := mul_le_mul_of_nonneg_left (hX.trans (show _ ≤ |H| * (1011 / 1000) / 2 ^ 65 + 1 / 2 ^ 390 by
      linarith only [hz, hHa])) (show 0 ≤ κ by linarith only [hκ0])
    linarith only [k, hHF, hκ1, hF]
  have eq : s + L - (f0 + κ * Real.arctan H) = (L - (L1 + e)) + (L1 - (c + x1)) +
      (x1 - (f0 - fh + κ * H - ph)) + (c - κ * (Real.arctan zh - zh)) +
      κ * (Real.arctan zh - Real.arctan H - (zh - H)) := by linear_combination hs
  rw [eq]
  have k1 := abs_add_le ((L - (L1 + e)) + (L1 - (c + x1)) + (x1 - (f0 - fh + κ * H - ph)) +
    (c - κ * (Real.arctan zh - zh))) (κ * (Real.arctan zh - Real.arctan H - (zh - H)))
  have k2 := abs_add4 (L - (L1 + e)) (L1 - (c + x1)) (x1 - (f0 - fh + κ * H - ph))
    (c - κ * (Real.arctan zh - zh))
  linarith only [k1, k2, hX', hc, hz3, hx, e2, e3, ka, kb, hcF, hxs, hL1, he, hF]

end Mathri.Atan2
