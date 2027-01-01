/-
The polynomial (`zm_poly_real`) and the sum (`zm_sum_real`) of the every-mode first stage of the binary64 `atan2` on real
numbers, every operation within `2^-52` of its exact result, relatively.
-/
module

public import Mathri.Atan.F64.CR.ZKerR
import all Mathri.Atan.F64.CR.ZKerR
import all Mathri.Atan2.F64.CR.ZKerR
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.F64 Mathri.Atan Mathri.Atan2

set_option exponentiation.threshold 2000

private theorem zm_poly_eval {x S u v w P C3 C5 C7 C9 : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 0.000063)
    (h3 : |C3 - -1 / 3| ≤ 1 / 2 ^ 55) (h5 : |C5 - 1 / 5| ≤ 1 / 2 ^ 55) (h7 : |C7 - -1 / 7| ≤ 1 / 2 ^ 55)
    (h9 : |C9 - 1 / 9| ≤ 1 / 2 ^ 55) (eS : |S - x| ≤ |x| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eu : |u - (S * C9 + C7)| ≤ |S * C9 + C7| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ev : |v - (S * C5 + C3)| ≤ |S * C5 + C3| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ew : |w - S * S| ≤ |S * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eP : |P - (w * u + v)| ≤ |w * u + v| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |P - kzP9 x| ≤ 0.85 / 2 ^ 52 ∧ |P| ≤ 0.334 := by
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 0.0001 / 2 ^ 52 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 55 = 0.125 / 2 ^ 52 := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 52 ≤ 0.0000001 := by norm_num
  have t4 : (0 : ℝ) < 1 / 2 ^ 52 := by positivity
  rw [t2] at h3 h5 h7 h9
  rw [abs_of_nonneg h0] at eS
  have dS : |S - x| ≤ 0.0002 / 2 ^ 52 := by linarith only [eS, hx, t1, t4]
  have ax : |x| ≤ 0.000063 := by rw [abs_of_nonneg h0]; exact hx
  have bS : |S| ≤ 0.000064 := by have := abs_le_of_sub dS; linarith only [this, ax, t3]
  have b9 : |C9| ≤ 0.2 := by
    have := abs_le_of_sub h9; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)] at this; linarith only [this, t3]
  have b5 : |C5| ≤ 0.21 := by
    have := abs_le_of_sub h5; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this; linarith only [this, t3]
  have b7 : |C7| ≤ 0.143 := by
    have := abs_le_of_sub h7; rw [show |(-1 / 7 : ℝ)| = 1 / 7 by norm_num [abs_div]] at this; linarith only [this, t3]
  have b3 : |C3| ≤ 0.33334 := by
    have := abs_le_of_sub h3; rw [show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num [abs_div]] at this; linarith only [this, t3]
  -- the steps
  have k1 := (abs_add_le (S * C9) C7).trans (add_le_add (pm bS b9) b7)
  have k2 := (abs_add_le (S * C5) C3).trans (add_le_add (pm bS b5) b3)
  have bu : |u| ≤ 0.15 := by have := abs_le_of_sub eu; linarith only [this, k1, t1, t3]
  have k3 := pm bS bS
  have bw : |w| ≤ 0.00000001 := by have := abs_le_of_sub ew; linarith only [this, k3, t1, t3]
  have k4 := pm bw bu
  have bv : |v| ≤ 0.33336 := by have := abs_le_of_sub ev; linarith only [this, k2, t1, t3]
  have k5 := (abs_add_le (w * u) v).trans (add_le_add k4 bv)
  have bP : |P| ≤ 0.334 := by have := abs_le_of_sub eP; linarith only [this, k5, t1, t3]
  refine ⟨?_, bP⟩
  -- `v`
  have v1 : |S * C5 + C3 - (x * (1 / 5) + -1 / 3)| ≤ 0.126 / 2 ^ 52 := by
    rw [show S * C5 + C3 - (x * (1 / 5) + -1 / 3) = (S - x) * C5 + x * (C5 - 1 / 5) + (C3 - -1 / 3) by ring]
    have j1 := abs_add_three ((S - x) * C5) (x * (C5 - 1 / 5)) (C3 - -1 / 3)
    have j2 := pm dS b5
    have j3 := pm ax h5
    linarith only [j1, j2, j3, h3, t4]
  have v2 : |v - (x * (1 / 5) + -1 / 3)| ≤ 0.47 / 2 ^ 52 := by
    have := abs_add_le (v - (S * C5 + C3)) (S * C5 + C3 - (x * (1 / 5) + -1 / 3))
    rw [sub_add_sub_cancel] at this
    linarith only [this, ev, k2, v1, t1, t4]
  -- `u`
  have u1 : |u - (x * (1 / 9) + -1 / 7)| ≤ 0.5 / 2 ^ 52 := by
    have j1 := abs_add4 (u - (S * C9 + C7)) ((S - x) * C9) (x * (C9 - 1 / 9)) (C7 - -1 / 7)
    rw [show u - (S * C9 + C7) + (S - x) * C9 + x * (C9 - 1 / 9) + (C7 - -1 / 7) = u - (x * (1 / 9) + -1 / 7) by ring]
      at j1
    have j2 := pm dS b9
    have j3 := pm ax h9
    linarith only [j1, j2, j3, h7, eu, k1, t1, t4]
  -- `w`
  have w1 : |w - x * x| ≤ 0.001 / 2 ^ 52 := by
    have j1 := abs_add_three (w - S * S) ((S - x) * S) (x * (S - x))
    rw [show w - S * S + (S - x) * S + x * (S - x) = w - x * x by ring] at j1
    have j2 := pm dS bS
    have j3 := pm ax dS
    linarith only [j1, j2, j3, ew, k3, t1, t4]
  have wu : |w * u - x * x * (x * (1 / 9) + -1 / 7)| ≤ 0.001 / 2 ^ 52 := by
    have j1 := abs_add_le ((w - x * x) * u) (x * x * (u - (x * (1 / 9) + -1 / 7)))
    rw [show (w - x * x) * u + x * x * (u - (x * (1 / 9) + -1 / 7)) = w * u - x * x * (x * (1 / 9) + -1 / 7) by ring] at j1
    have j2 := pm w1 bu
    have j3 := pm (pm ax ax) u1
    linarith only [j1, j2, j3, t4]
  have e : P - kzP9 x = (P - (w * u + v)) + (w * u - x * x * (x * (1 / 9) + -1 / 7)) + (v - (x * (1 / 5) + -1 / 3)) := by
    unfold kzP9; ring
  rw [e]
  have j := abs_add_three (P - (w * u + v)) (w * u - x * x * (x * (1 / 9) + -1 / 7)) (v - (x * (1 / 5) + -1 / 3))
  linarith only [j, eP, k5, wu, v2, t1, t4]

/-- **The polynomial**: `T·P` against `arctan h - h`. -/
theorem zm_poly_real {h S T u v w P C3 C5 C7 C9 : ℝ} (hh : |h| ≤ 1 / 127)
    (h3 : |C3 - -1 / 3| ≤ 1 / 2 ^ 55) (h5 : |C5 - 1 / 5| ≤ 1 / 2 ^ 55) (h7 : |C7 - -1 / 7| ≤ 1 / 2 ^ 55)
    (h9 : |C9 - 1 / 9| ≤ 1 / 2 ^ 55) (eS : |S - h * h| ≤ |h * h| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eT : |T - h * S| ≤ |h * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eu : |u - (S * C9 + C7)| ≤ |S * C9 + C7| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ev : |v - (S * C5 + C3)| ≤ |S * C5 + C3| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ew : |w - S * S| ≤ |S * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eP : |P - (w * u + v)| ≤ |w * u + v| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |P| ≤ 0.334 ∧ |T| ≤ 1 ∧ |T * P - (Real.arctan h - h)| ≤ 0.00011 / 2 ^ 52 * |h| + 1 / 2 ^ 900 ∧
      |T * P| ≤ 0.000022 * |h| + 1 / 2 ^ 900 := by
  have hx0 : 0 ≤ h * h := mul_self_nonneg h
  have hx : h * h ≤ 0.0000621 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨p1, p2⟩ := zm_poly_eval hx0 (hx.trans (by norm_num)) h3 h5 h7 h9 eS eu ev ew eP
  have hser := kz_ser hh
  have a0 := abs_nonneg h
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 0.0001 * (1 / 2 ^ 900) := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 52 ≤ 0.0000001 := by norm_num
  have t9 : (1 : ℝ) / 2 ^ 900 ≤ 0.0001 := by norm_num
  have p0 : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  have hax : |h * h| ≤ 0.0000621 := by rw [abs_of_nonneg hx0]; exact hx
  have dT : |T - h * (h * h)| ≤ 0.0001243 / 2 ^ 52 * |h| + 0.0003 * (1 / 2 ^ 900) := by
    have bS := abs_le_of_sub eS
    have j1 := abs_add_le (T - h * S) (h * (S - h * h))
    rw [show T - h * S + h * (S - h * h) = T - h * (h * h) by ring] at j1
    have bS' : |S| ≤ 0.00006211 := by
      have : |h * h| / 2 ^ 52 ≤ 0.0000621 * 0.0000001 := by
        rw [div_eq_mul_one_div]; exact mul_le_mul hax t3 (by positivity) (by norm_num)
      linarith only [bS, this, hax, t1, t9]
    have eS' : |S - h * h| ≤ 0.0000621 / 2 ^ 52 + 1 / 2 ^ 1000 := by linarith only [eS, hax]
    have j2 := pm (le_refl |h|) bS'
    have j3 := pm (le_refl |h|) eS'
    have j4 : |h| * (1 / 2 ^ 1000) ≤ 1 * (1 / 2 ^ 1000) := mul_le_mul_of_nonneg_right (hh.trans (by norm_num)) (by positivity)
    linarith only [j1, j2, j3, j4, eT, t1, p0, a0]
  have hc : |h * (h * h)| ≤ 0.0000621 * |h| := by
    have := pm (le_refl |h|) hax; linarith only [this]
  have bT := abs_le_of_sub dT
  have ht : 0.0001243 / 2 ^ 52 * |h| ≤ 0.00000001 * |h| := by
    refine mul_le_mul_of_nonneg_right ?_ a0; norm_num
  have bT' : |T| ≤ 0.00006211 * |h| + 0.0003 * (1 / 2 ^ 900) := by linarith only [bT, hc, ht]
  refine ⟨p2, by linarith only [bT', hh, t9], ?_, ?_⟩
  · have e : T * P - (Real.arctan h - h) = (T - h * (h * h)) * P + h * (h * h) * (P - kzP9 (h * h)) +
        -(Real.arctan h - (h + h * (h * h) * kzP9 (h * h))) := by ring
    rw [e]
    have j1 := abs_add_three ((T - h * (h * h)) * P) (h * (h * h) * (P - kzP9 (h * h)))
      (-(Real.arctan h - (h + h * (h * h) * kzP9 (h * h))))
    rw [abs_neg] at j1
    have j2 := pm dT p2
    have j3 := pm hc p1
    have j4 : |h| * (h * h) / 2 ^ 55 ≤ |h| * 0.0000621 / 2 ^ 55 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx a0) (by positivity)
    linarith only [j1, j2, j3, j4, hser, p0, a0]
  · have := pm bT' p2; linarith only [this, p0, a0]

/-- **The sum**, on real numbers. -/
theorem zm_sum_real {F H z c f0 fh x1 e s L1 L a : ℝ} (hF : 1 / 2 ^ 100 ≤ F) (hF4 : F ≤ 4) (ha : a ≤ 2 * F)
    (hHF : |H| ≤ 1.01 * F) (hH1 : |H| ≤ 1 / 128) (hz : |z - H| ≤ 4.3 / 2 ^ 52 * |H| + 3 / 2 ^ 52 * a)
    (hz1 : |z| ≤ 1 / 127) (hc : |c - (Real.arctan z - z)| ≤ 0.00011 / 2 ^ 52 * |z| + 1 / 2 ^ 900)
    (hcb : |c| ≤ 0.000022 * |z| + 1 / 2 ^ 900) (hfh : |fh + z| ≤ 20 * F)
    (hs : |s - (fh + z)| ≤ |fh + z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (he : |e - (fh + z - s)| ≤ |fh + z - s| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hx : |x1 - (f0 - fh + H - z)| ≤ F / 2 ^ 72) (hxs : |x1| ≤ F / 2 ^ 40)
    (e2 : |L1 - (c + x1)| ≤ |c + x1| / 2 ^ 52 + 1 / 2 ^ 1000) (e3 : |L - (L1 + e)| ≤ |L1 + e| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |s + L - (f0 + Real.arctan H)| ≤ 0.0011 / 2 ^ 52 * F ∧ |L| ≤ 1 / 4000 * F := by
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  have tη : (1 : ℝ) / 2 ^ 900 ≤ 0.000001 / 2 ^ 52 * F := by
    have := mul_le_mul_of_nonneg_left hF (show (0 : ℝ) ≤ 0.000001 / 2 ^ 52 by positivity)
    exact le_trans (by norm_num) this
  have tη' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have t3 : 1 / 2 ^ 52 * F ≤ 0.0000001 * F := mul_le_mul_of_nonneg_right (by norm_num) hF0.le
  have hzH : |z - H| ≤ 10.4 / 2 ^ 52 * F := by linarith only [hz, hHF, ha, hF0]
  have hzF : |z| ≤ 1.0101 * F := by have := abs_le_of_sub hzH; linarith only [this, hHF, t3, hF0]
  have hp := kq_pert hz1 hH1 (by
    have t : (10.4 : ℝ) / 2 ^ 52 * 4 ≤ 1 / 2 ^ 40 := by norm_num
    have := mul_le_mul_of_nonneg_left hF4 (show (0 : ℝ) ≤ 10.4 / 2 ^ 52 by positivity)
    linarith only [hzH, this, t])
  have hp' : |Real.arctan z - Real.arctan H - (z - H)| ≤ 0.00065 / 2 ^ 52 * F := by
    have := mul_le_mul_of_nonneg_right hzH (show (0 : ℝ) ≤ 101 / 100 / 2 ^ 14 by positivity)
    linarith only [hp, this, hF0]
  have hcF : |c| ≤ 0.0000223 * F := by linarith only [hcb, hzF, tη, t3, hF0]
  have hc' : |c - (Real.arctan z - z)| ≤ 0.000113 / 2 ^ 52 * F := by linarith only [hc, hzF, tη, hF0]
  have ds : |fh + z - s| ≤ 20.1 / 2 ^ 52 * F := by rw [abs_sub_comm]; linarith only [hs, hfh, tη, tη', hF0]
  have he' : |e - (fh + z - s)| ≤ 0.00001 / 2 ^ 52 * F := by linarith only [he, ds, tη, tη', t3, hF0]
  have hea : |e| ≤ 0.0000021 * F := by have := abs_le_of_sub he'; linarith only [this, ds, t3, hF0]
  have k1 := abs_add_le c x1
  have hL1 : |L1| ≤ 0.0000224 * F := by have := abs_le_of_sub e2; linarith only [this, k1, hcF, hxs, tη, tη', t3, hF0]
  have k2 := abs_add_le L1 e
  have hL : |L| ≤ 0.000025 * F := by have := abs_le_of_sub e3; linarith only [this, k2, hL1, hea, tη, tη', t3, hF0]
  refine ⟨?_, by linarith only [hL, hF0]⟩
  rw [show s + L - (f0 + Real.arctan H) = (L - (L1 + e)) + (L1 - (c + x1)) + (e - (fh + z - s)) +
    (c - (Real.arctan z - z)) + (x1 - (f0 - fh + H - z)) + (Real.arctan z - Real.arctan H - (z - H)) by ring]
  have j1 := abs_add4 (L - (L1 + e)) (L1 - (c + x1)) (e - (fh + z - s)) (c - (Real.arctan z - z))
  have j2 := abs_add_three ((L - (L1 + e)) + (L1 - (c + x1)) + (e - (fh + z - s)) +
    (c - (Real.arctan z - z))) (x1 - (f0 - fh + H - z)) (Real.arctan z - Real.arctan H - (z - H))
  linarith only [j1, j2, e3, e2, k1, k2, hL1, hea, hcF, hxs, he', hc', hx, hp', tη, tη', hF0]

end Mathri.Atan2.F64.AnyMode
