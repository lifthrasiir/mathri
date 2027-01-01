/-
The quotient of the every-mode kernel `Mathri.Atan2.Row.KerM` on real numbers (`kmq_real`): every operation within
`2^-52` of its exact result, relatively.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The quotient on real numbers. -/
theorem kmq_real {a n e nh d dh dl g R z r0 r1 r : ℝ} (ha : 0 ≤ a) (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 2)
    (hg : |g| = 1) (hn : nh - e = n) (he : |e| ≤ 1.3 / 2 ^ 52 * a) (hna : |n| ≤ a) (tη : 1 / 2 ^ 1000 ≤ a / 2 ^ 400)
    (edh : |dh - d| ≤ d / 2 ^ 52 + 1 / 2 ^ 1000) (edl : |dl - (d - dh)| ≤ |d - dh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eR : |R - 1 / (g * dh)| ≤ |1 / (g * dh)| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ez : |z - nh * R| ≤ |nh * R| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e0 : |r0 - (-z * (g * dh) + nh)| ≤ |-z * (g * dh) + nh| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e1 : |r1 - (r0 - e)| ≤ |r0 - e| / 2 ^ 52 + 1 / 2 ^ 1000)
    (e2 : |r - (-z * (g * dl) + r1)| ≤ |-z * (g * dl) + r1| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |z + R * r - g * (n / d)| ≤ a / 2 ^ 95 ∧ |z - g * (n / d)| ≤ 4.3 / 2 ^ 52 * |n / d| + 3 / 2 ^ 52 * a ∧
      |R * r| ≤ a / 2 ^ 47 ∧ |r| ≤ a / 2 ^ 48 := by
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 400 := by norm_num
  have hd0 : 0 < d := by linarith only [hd1]
  have hdh1 : 49 / 100 ≤ dh := by
    have := (abs_le.1 edh).1
    have t : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 1 / 100 := by norm_num
    linarith only [this, hd1, hd2, t, t1]
  have hdh2 : dh ≤ 201 / 100 := by
    have := (abs_le.1 edh).2
    have t : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 1 / 100 := by norm_num
    linarith only [this, hd2, t, t1]
  have hdh0 : 0 < dh := by linarith only [hdh1]
  have gg : g * g = 1 := by rw [← abs_mul_abs_self, hg, one_mul]
  have g0 : g ≠ 0 := by rintro rfl; simp at hg
  have hdl : |dl| ≤ 2.1 / 2 ^ 52 := by
    have k := abs_le_of_sub edl
    rw [abs_sub_comm d dh] at k
    have t : (2 : ℝ) / 2 ^ 52 * (1 + 1 / 2 ^ 52) + 3 / 2 ^ 400 ≤ 2.1 / 2 ^ 52 := by norm_num
    linarith only [k, edh, hd2, t, t1]
  have hdd : |d - (dh + dl)| ≤ 2.1 / 2 ^ 104 := by
    rw [show d - (dh + dl) = -(dl - (d - dh)) by ring, abs_neg]
    rw [abs_sub_comm d dh] at edl
    have t : (2 : ℝ) / 2 ^ 104 + 2 / 2 ^ 400 ≤ 2.1 / 2 ^ 104 := by norm_num
    linarith only [edl, edh, hd2, t, t1]
  -- `R`
  have aD : |1 / (g * dh)| = 1 / dh := by rw [abs_div, abs_one, abs_mul, hg, one_mul, abs_of_pos hdh0]
  have i1 : 1 / dh ≤ 2.05 := by rw [div_le_iff₀ hdh0]; linarith only [hdh1]
  rw [aD] at eR
  have hR : |R| ≤ 2.06 := by
    have k := abs_le_of_sub eR
    rw [aD] at k
    have t : (2.05 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 0.01 := by norm_num
    linarith only [k, i1, t, t1]
  have hRD : |R * (g * dh) - 1| ≤ 1.01 / 2 ^ 52 := by
    rw [show R * (g * dh) - 1 = (R - 1 / (g * dh)) * (g * dh) by field_simp, abs_mul, abs_mul, hg, one_mul,
      abs_of_pos hdh0]
    have k := mul_le_mul_of_nonneg_right eR hdh0.le
    have e : 1 / dh / 2 ^ 52 * dh = 1 / 2 ^ 52 := by field_simp
    have t : (3 : ℝ) / 2 ^ 400 ≤ 0.01 / 2 ^ 52 := by norm_num
    have k2 := mul_le_mul_of_nonneg_left hdh2 (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
    linarith only [k, e, t, t1, k2]
  have hRd : |R - g / d| ≤ 5 / 2 ^ 52 := by
    have e : R - g / d = (R - 1 / (g * dh)) + g * ((d - dh) / (d * dh)) := by
      have : 1 / (g * dh) = g / dh := by rw [div_eq_div_iff (mul_ne_zero g0 hdh0.ne') hdh0.ne']; linear_combination (-dh) * gg
      rw [this]; field_simp; ring
    rw [e]
    have k := abs_add_le (R - 1 / (g * dh)) (g * ((d - dh) / (d * dh)))
    have k2 : |g * ((d - dh) / (d * dh))| ≤ 2.2 / 2 ^ 52 := by
      rw [abs_mul, hg, one_mul, abs_div, abs_of_pos (mul_pos hd0 hdh0), div_le_iff₀ (mul_pos hd0 hdh0), abs_sub_comm]
      have k3 := mul_le_mul_of_nonneg_left hdh1 hd0.le
      have t : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 52 := by norm_num
      linarith only [k3, edh, hd1, t, t1]
    have t : (2.05 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 2.06 / 2 ^ 52 := by norm_num
    linarith only [k, k2, eR, i1, t, t1]
  -- `z`
  have hnh : |nh| ≤ |n| + |e| := by rw [← sub_add_cancel nh e, hn]; exact abs_add_le _ _
  have hnh1 : |nh| ≤ 1.01 * a := by
    have t : (1.3 : ℝ) / 2 ^ 52 ≤ 0.01 := by norm_num
    have := mul_le_mul_of_nonneg_right t ha
    linarith only [hnh, he, hna, this]
  have pR : |nh * R| ≤ 2.06 * |nh| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hR (abs_nonneg nh); linarith only [this]
  have hz : |z| ≤ 2.07 * |nh| + 1 / 2 ^ 1000 := by
    have k := abs_le_of_sub ez
    linarith only [k, pR, abs_nonneg nh]
  have hz1 : |z| ≤ 2.1 * a := by
    have t : a / 2 ^ 400 ≤ 0.005 * a := by
      have : (1 : ℝ) / 2 ^ 400 ≤ 0.005 := by norm_num
      have := mul_le_mul_of_nonneg_right this ha; linarith only [this]
    linarith only [hz, hnh1, t, tη]
  -- the first remainder
  have hw0 : |-z * (g * dh) + nh| ≤ 3.1 / 2 ^ 52 * |nh| + 3 * (1 / 2 ^ 1000) := by
    rw [show -z * (g * dh) + nh = -((z - nh * R) * (g * dh)) + -(nh * (R * (g * dh) - 1)) by ring]
    have k := abs_add_le (-((z - nh * R) * (g * dh))) (-(nh * (R * (g * dh) - 1)))
    rw [abs_neg, abs_neg, abs_mul (z - nh * R), abs_mul g, hg, one_mul, abs_of_pos hdh0, abs_mul nh] at k
    have k2 := mul_le_mul_of_nonneg_left hRD (abs_nonneg nh)
    have k3 : |nh * R| * dh ≤ |nh| * (1 + 1.01 / 2 ^ 52) := by
      have : |nh * R| * dh = |nh| * |R * (g * dh)| := by
        rw [abs_mul, abs_mul R, abs_mul g, hg, one_mul, abs_of_pos hdh0]; ring
      rw [this]
      have h := abs_le_of_sub hRD
      rw [abs_one] at h
      exact mul_le_mul_of_nonneg_left h (abs_nonneg nh)
    have k4 := mul_le_mul_of_nonneg_right ez hdh0.le
    have k5 := mul_le_mul_of_nonneg_left hdh2 (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
    have := abs_nonneg nh
    linarith only [k, k2, k3, k4, k5, this]
  have ta : a / 2 ^ 400 ≤ 0.001 / 2 ^ 104 * a := by
    have : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 104 := by norm_num
    have := mul_le_mul_of_nonneg_right this ha; linarith only [this]
  have hw0a : |-z * (g * dh) + nh| ≤ 3.2 / 2 ^ 52 * a := by linarith only [hw0, hnh1, ta, tη, ha]
  have hzl : |z * (g * dl)| ≤ 4.5 / 2 ^ 52 * a := by
    rw [abs_mul, abs_mul, hg, one_mul]
    have := mul_le_mul hz1 hdl (abs_nonneg _) (by linarith only [ha]); linarith only [this, ha]
  -- `w`, what `z` misses of the numerator
  obtain ⟨w, hw⟩ : ∃ w, w = n - z * g * d := ⟨_, rfl⟩
  have ew : w = (-z * (g * dh) + nh) - e - z * (g * dl) - z * g * (d - (dh + dl)) := by
    rw [hw, ← hn]; ring
  have hzd : |z * g * (d - (dh + dl))| ≤ 4.5 / 2 ^ 104 * a := by
    rw [abs_mul, abs_mul, hg, mul_one]
    have := mul_le_mul hz1 hdd (abs_nonneg _) (by linarith only [ha]); linarith only [this, ha]
  have hwa : |w| ≤ 9.1 / 2 ^ 52 * a := by
    rw [ew]
    have k1 := abs_sub (-z * (g * dh) + nh - e - z * (g * dl)) (z * g * (d - (dh + dl)))
    have k2 := abs_sub (-z * (g * dh) + nh - e) (z * (g * dl))
    have k3 := abs_sub (-z * (g * dh) + nh) e
    linarith only [k1, k2, k3, hw0a, he, hzl, hzd, ha]
  -- `r`
  have hr0 : |r0| ≤ 3.3 / 2 ^ 52 * a := by
    have := abs_le_of_sub e0; linarith only [this, hw0a, tη, ta, ha]
  have hr0e : |r0 - e| ≤ 4.7 / 2 ^ 52 * a := by
    have := abs_sub r0 e; linarith only [this, hr0, he, ha]
  have hr1 : |r1| ≤ 4.8 / 2 ^ 52 * a := by
    have := abs_le_of_sub e1; linarith only [this, hr0e, tη, ta, ha]
  have hr2 : |-z * (g * dl) + r1| ≤ 9.4 / 2 ^ 52 * a := by
    have := abs_add_le (-z * (g * dl)) r1
    rw [show -z * (g * dl) = -(z * (g * dl)) by ring, abs_neg] at this
    rw [show -z * (g * dl) = -(z * (g * dl)) by ring]
    linarith only [this, hzl, hr1, ha]
  have hrw : |r - w| ≤ 24 / 2 ^ 104 * a := by
    rw [show r - w = (r - (-z * (g * dl) + r1)) + (r1 - (r0 - e)) + (r0 - (-z * (g * dh) + nh)) +
      z * g * (d - (dh + dl)) by rw [ew]; ring]
    have k1 := abs_add_le ((r - (-z * (g * dl) + r1)) + (r1 - (r0 - e)) + (r0 - (-z * (g * dh) + nh)))
      (z * g * (d - (dh + dl)))
    have k2 := abs_add_three (r - (-z * (g * dl) + r1)) (r1 - (r0 - e)) (r0 - (-z * (g * dh) + nh))
    linarith only [k1, k2, e0, e1, e2, hw0a, hr0e, hr2, hzd, tη, ta, ha]
  have eH : g * (n / d) = z + w * (g / d) := by
    rw [hw]; field_simp; linear_combination (z * d) * gg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show z + R * r - g * (n / d) = R * (r - w) + w * (R - g / d) by rw [eH]; ring]
    have k := abs_add_le (R * (r - w)) (w * (R - g / d))
    have k1 := pm hR hrw
    have k2 := pm hwa hRd
    have t : (2.06 * 24 + 9.1 * 5 : ℝ) / 2 ^ 104 ≤ 1 / 2 ^ 95 := by norm_num
    have := mul_le_mul_of_nonneg_right t ha
    linarith only [k, k1, k2, this]
  · rw [show z - g * (n / d) = -(w * (g / d)) by rw [eH]; ring, abs_neg, abs_mul, abs_div, hg, abs_of_pos hd0]
    have hnd : |n| = |n / d| * d := by rw [abs_div, abs_of_pos hd0]; field_simp
    have hzl2 : |z * (g * dl)| ≤ 1.03 * (d / 2 ^ 52 * |nh| / dh) + 0.01 / 2 ^ 52 * a := by
      have z2 : |z| ≤ 1.01 * (|nh| / dh) + 1 / 2 ^ 1000 := by
        have k := abs_le_of_sub ez
        have k2 : |nh * R| ≤ |nh| / dh * (1 + 1.01 / 2 ^ 52) := by
          have h := abs_le_of_sub hRD
          rw [abs_one, abs_mul, abs_mul g, hg, one_mul, abs_of_pos hdh0] at h
          rw [abs_mul, div_mul_eq_mul_div, le_div_iff₀ hdh0]
          have := mul_le_mul_of_nonneg_left h (abs_nonneg nh); linarith only [this]
        have := div_nonneg (abs_nonneg nh) hdh0.le
        linarith only [k, k2, this]
      have l2 : |dl| ≤ 1.01 * d / 2 ^ 52 := by
        have k := abs_le_of_sub edl
        rw [abs_sub_comm d dh] at k
        have t : (3 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 52 := by norm_num
        linarith only [k, edh, hd1, t, t1]
      rw [abs_mul, abs_mul, hg, one_mul]
      have q0 := div_nonneg (abs_nonneg nh) hdh0.le
      have k := mul_le_mul z2 l2 (abs_nonneg _) (by linarith only [q0, show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity])
      have e : d / 2 ^ 52 * |nh| / dh = (|nh| / dh) * (d / 2 ^ 52) := by ring
      rw [e]
      have q1 := mul_nonneg q0 (div_nonneg hd0.le (show (0 : ℝ) ≤ 2 ^ 52 by positivity))
      have q2 : 1 / 2 ^ 1000 * (1.01 * d / 2 ^ 52) ≤ 0.01 / 2 ^ 52 * a := by
        have h1 := mul_le_mul_of_nonneg_right tη (show (0 : ℝ) ≤ 1.01 * d / 2 ^ 52 by positivity)
        have h2 : a / 2 ^ 400 * (1.01 * d / 2 ^ 52) ≤ a / 2 ^ 400 * 1 :=
          mul_le_mul_of_nonneg_left (by have : (2.02 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
                                        linarith only [this, hd2]) (by positivity)
        linarith only [h1, h2, ta, ha]
      linarith only [k, q1, q2]
    have hdr : d / 2 ^ 52 * |nh| / dh ≤ 1.001 / 2 ^ 52 * |nh| := by
      rw [div_le_iff₀ hdh0]
      have h1 : d ≤ 1.001 * dh := by
        have := (abs_le.1 edh).1
        have t : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 0.0001 := by norm_num
        linarith only [this, hd2, hdh1, t, t1]
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg nh)
      linarith only [this]
    have hwn : |w| ≤ 4.2 / 2 ^ 52 * |nh| + 1.32 / 2 ^ 52 * a := by
      rw [ew]
      have k1 := abs_sub (-z * (g * dh) + nh - e - z * (g * dl)) (z * g * (d - (dh + dl)))
      have k2 := abs_sub (-z * (g * dh) + nh - e) (z * (g * dl))
      have k3 := abs_sub (-z * (g * dh) + nh) e
      have t : (4.5 : ℝ) / 2 ^ 104 * a ≤ 0.001 / 2 ^ 52 * a := mul_le_mul_of_nonneg_right (by norm_num) ha
      linarith only [k1, k2, k3, hw0, he, hzl2, hdr, hzd, tη, ta, ha, t, abs_nonneg nh]
    rw [hnd] at hnh
    have t : (4.2 : ℝ) / 2 ^ 52 * (1.3 / 2 ^ 52 * a) ≤ 0.001 / 2 ^ 52 * a := by
      have : (4.2 : ℝ) / 2 ^ 52 * (1.3 / 2 ^ 52) ≤ 0.001 / 2 ^ 52 := by norm_num
      have := mul_le_mul_of_nonneg_right this ha; linarith only [this]
    have had : a ≤ 2 * a * d := by
      have := mul_le_mul_of_nonneg_left hd1 ha; linarith only [this]
    have nd0 := mul_nonneg (abs_nonneg (n / d)) hd0.le
    rw [mul_one_div, div_le_iff₀ hd0]
    linarith only [hwn, hnh, he, t, had, nd0]
  · rw [show R * r = R * (r - w) + R * w by ring]
    have k := abs_add_le (R * (r - w)) (R * w)
    have k1 := pm hR hrw
    have k2 := pm hR hwa
    have t : (2.06 * 9.2 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 47 := by norm_num
    have := mul_le_mul_of_nonneg_right t ha
    linarith only [k, k1, k2, this, ha]
  · have := abs_le_of_sub e2
    linarith only [this, hr2, tη, ta, ha]

end Mathri.Atan2.Row
