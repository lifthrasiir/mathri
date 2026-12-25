/-
The error of the compensated row kernel of the binary64 `p0` of `atan2` and `atan2pi`
(`Mathri.Atan2.F64.P0.RowFn`) on real numbers, `F = |f|` the size of the result: the quotient
(`kc_quot`, `kc_head`), the polynomial (`kc_poly`) and the sum (`kc_sum`), which is within `0.49·2^-53·F`
of `f` before the last rounding.
-/
module

public import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64

set_option exponentiation.threshold 2000

/-- `arctan h - h` is small. -/
theorem kc_atan {h : ℝ} (hh : |h| ≤ 0.04) : |Real.arctan h - h| ≤ |h| * 0.0017 := by
  have hs := Mathri.Real.atan_series_err (show |h| < 1 by linarith only [hh]) 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at hs
  have h2 : h ^ 2 ≤ 0.0016 := by
    have h0 := abs_nonneg h
    rw [← sq_abs]; nlinarith only [hh, h0]
  refine hs.trans ?_
  rw [div_le_iff₀ (by linarith only [h2])]
  have h0 := abs_nonneg h
  have := mul_le_mul_of_nonneg_left h2 h0
  linarith only [this, h0]

/-- The perturbation of `arctan z - z`. -/
theorem kc_pert {z H : ℝ} (hz : |z| ≤ 0.04) (hH : |H| ≤ 0.04) (hzH : |z - H| ≤ 1 / 2 ^ 40) :
    |Real.arctan z - Real.arctan H - (z - H)| ≤ |z - H| * 0.004 := by
  have hp : |z * H| ≤ 0.04 * 0.04 := pm hz hH
  have hp' := abs_le.1 hp
  have hD : 0 < 1 + z * H := by linarith only [hp'.1]
  rw [Mathri.Real.arctan_sub_eq (by linarith only [hp'.1])]
  set d := (z - H) / (1 + z * H) with hd
  have h0 := abs_nonneg (z - H)
  have hda : |d| ≤ |z - H| * 1.002 := by
    rw [hd, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    nlinarith only [h0, hp'.1]
  have he : |d - (z - H)| ≤ |z - H| * 0.00161 := by
    rw [show d - (z - H) = -((z - H) * (z * H) / (1 + z * H)) by rw [hd]; field_simp; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos hD, div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left hp h0
    nlinarith only [this, h0, hp'.1]
  have ha := kc_atan (h := d) (by
    have t : (1 : ℝ) / 2 ^ 40 ≤ 0.01 := by norm_num
    linarith only [hda, hzH, t])
  rw [show Real.arctan d - (z - H) = (Real.arctan d - d) + (d - (z - H)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [ha, he, hda, h0]

/-- The quotient of the rounded operands: `z + R·r`. -/
theorem kc_quot {N D z R r : ℝ} (hD1 : 1 ≤ |D|) (hD2 : |D| ≤ 3)
    (ez : |z - N / D| ≤ 3 / 9007199254740992 * |N / D| + 1 / 2 ^ 398)
    (eR : |R - 1 / D| ≤ 1 / 9007199254740992 * |1 / D| + 1 / 2 ^ 400)
    (er : |r - (N - z * D)| ≤ |N| / 2 ^ 74 + 1 / 2 ^ 396) :
    |z + R * r - N / D| ≤ |N / D| / 2 ^ 70 + 1 / 2 ^ 390 := by
  have hD0 : 0 < |D| := by linarith only [hD1]
  have hDn : D ≠ 0 := abs_pos.1 hD0
  have hN : |N| = |N / D| * |D| := by rw [abs_div]; field_simp
  have hN3 : |N| ≤ 3 * |N / D| := by
    rw [hN]; have := mul_le_mul_of_nonneg_left hD2 (abs_nonneg (N / D)); linarith only [this]
  have h1 : |1 / D| ≤ 1 := by rw [abs_div, abs_one, div_le_one hD0]; exact hD1
  have hR : |R| ≤ 1.01 := by
    have := abs_le_of_sub eR
    have t : (1 : ℝ) / 9007199254740992 + 1 / 2 ^ 400 ≤ 0.01 := by norm_num
    linarith only [this, h1, t]
  have hRD : |R * D - 1| ≤ 2 / 2 ^ 53 := by
    rw [show R * D - 1 = (R - 1 / D) * D by field_simp, abs_mul]
    have k := mul_le_mul_of_nonneg_right eR hD0.le
    have e : |1 / D| * |D| = 1 := by rw [abs_div, abs_one]; field_simp
    have t : (3 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 53 := by norm_num
    linarith only [k, e, hD2, t]
  have e : z + R * r - N / D = R * (r - (N - z * D)) + -((R * D - 1) * (z - N / D)) := by
    field_simp; ring
  rw [e]
  have k1 := pm hR er
  have k2 := pm hRD ez
  have k3 := abs_add_le (R * (r - (N - z * D))) (-((R * D - 1) * (z - N / D)))
  rw [abs_neg] at k3
  linarith only [k1, k2, k3, hN3, abs_nonneg (N / D)]

/-- The rounded operands against the quotient `H = n/d`, with the sign `g`. -/
theorem kc_head {n d N D g : ℝ} (hg : |g| = 1) (hd : 1 ≤ d)
    (en : |N - n| ≤ 1 / 9007199254740992 * |n| + 1 / 2 ^ 400)
    (ed : |D - d| ≤ 1.51 / 2 ^ 53 * d + 2 / 2 ^ 400) :
    |N / (g * D) - g * (n / d)| ≤ 2.52 / 2 ^ 53 * |n / d| + 1 / 2 ^ 395 := by
  have hd0 : 0 < d := by linarith only [hd]
  have hD : d * (1 - 1.52 / 2 ^ 53) ≤ D := by
    have := (abs_le.1 ed).1
    have t : (2 : ℝ) / 2 ^ 400 ≤ 0.01 / 2 ^ 53 := by norm_num
    linarith only [this, hd, t]
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos hd0 (by norm_num)) hD
  have hgg : g * g = 1 := by rw [← abs_mul_abs_self, hg, one_mul]
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have e0 : N / (g * D) = g * (N / D) := by
    rw [div_eq_iff (mul_ne_zero hg0 hD0.ne')]
    field_simp; linear_combination (-N) * hgg
  set H := n / d with hH
  have hn : n = H * d := (div_mul_cancel₀ n hd0.ne').symm
  have hna : |n| = |H| * d := by rw [hn, abs_mul, abs_of_pos hd0]
  rw [e0, ← mul_sub, abs_mul, hg, one_mul,
    show N / D - H = ((N - n) - H * (D - d)) / D by rw [hn]; field_simp; ring, abs_div, abs_of_pos hD0,
    div_le_iff₀ hD0]
  have h0 := abs_nonneg H
  have k1 := abs_sub (N - n) (H * (D - d))
  have k2 : |H * (D - d)| ≤ |H| * (1.51 / 2 ^ 53 * d + 2 / 2 ^ 400) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ed h0
  have k3 := mul_le_mul_of_nonneg_left hD h0
  have k4 := mul_le_mul_of_nonneg_left hd h0
  have t : (2 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 53 := by norm_num
  have k5 := mul_le_mul_of_nonneg_left t h0
  rw [hna] at en
  have k6 : (1 : ℝ) / 2 ^ 395 * (d * (1 - 1.52 / 2 ^ 53)) ≤ 1 / 2 ^ 395 * D :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have hHd : 0 ≤ |H| * d := mul_nonneg h0 hd0.le
  linarith only [k1, k2, en, k3, k4, k5, k6, hd, hHd]

/-- **The polynomial's term** `T·P`, `T = RN(ph·S)`, `S = RN(z·z)`, against `κ·(arctan z - z)`. -/
theorem kc_poly {κ F z ph S T P : ℝ} (hκ : 0 ≤ κ) (hF : 1 / 2 ^ 61 ≤ F) (hz : |z| ≤ 0.0388)
    (hzF : κ * |z| ≤ 1.0011 * F) (hph : |ph - κ * z| ≤ 2.6 / 2 ^ 53 * (κ * |z|) + 1 / 2 ^ 190)
    (eS : |S - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (eT : |T - ph * S| ≤ 1 / 9007199254740992 * |ph * S| + 1 / 2 ^ 200) (hP : |P| ≤ 2)
    (eP : |z * (z * z) * P - (Real.arctan z - z)| ≤ |z| / 2 ^ 57) :
    |T * P - κ * (Real.arctan z - z)| ≤ 0.08 / 2 ^ 53 * F ∧ |T * P| ≤ 0.002 * F := by
  have hκz : 0 ≤ κ * |z| := mul_nonneg hκ (abs_nonneg z)
  have hs : |z * z| ≤ 0.00151 := (pm hz hz).trans (by norm_num)
  have hS : |S| ≤ 0.00152 := by
    have := abs_le_of_sub eS
    have t : (1 : ℝ) / 9007199254740992 * 0.00151 + 1 / 2 ^ 200 ≤ 0.00001 := by norm_num
    linarith only [this, hs, t]
  have hpa : |ph| ≤ 1.001 * (κ * |z|) + 1 / 2 ^ 190 := by
    have := abs_le_of_sub hph
    rw [abs_mul, abs_of_nonneg hκ] at this
    linarith only [this, hκz]
  have h1 : |T - κ * z * (z * z)| ≤ 0.0072 / 2 ^ 53 * (κ * |z|) + 1 / 2 ^ 185 := by
    have e : T - κ * z * (z * z) = (T - ph * S) + (ph - κ * z) * S + κ * z * (S - z * z) := by ring
    rw [e]
    have k1 := abs_add_three (T - ph * S) ((ph - κ * z) * S) (κ * z * (S - z * z))
    have k2 := pm hpa hS
    have k3 := pm hph hS
    have k4 : |κ * z * (S - z * z)| ≤ κ * |z| * (1 / 9007199254740992 * 0.00151 + 1 / 2 ^ 200) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left (eS.trans (by linarith only [hs])) hκz
    linarith only [k1, k2, k3, k4, eT, hκz]
  have h2 : |(T - κ * z * (z * z)) * P| ≤ 0.0145 / 2 ^ 53 * (κ * |z|) + 1 / 2 ^ 184 := by
    have := pm h1 hP; linarith only [this, hκz]
  have h3 : |κ * (z * (z * z) * P - (Real.arctan z - z))| ≤ κ * |z| / 2 ^ 57 := by
    rw [abs_mul, abs_of_nonneg hκ, mul_div_assoc]; exact mul_le_mul_of_nonneg_left eP hκ
  have h4 : |T * P - κ * (Real.arctan z - z)| ≤ 0.08 / 2 ^ 53 * F := by
    rw [show T * P - κ * (Real.arctan z - z) = (T - κ * z * (z * z)) * P +
      κ * (z * (z * z) * P - (Real.arctan z - z)) by ring]
    have := abs_add_le ((T - κ * z * (z * z)) * P) (κ * (z * (z * z) * P - (Real.arctan z - z)))
    linarith only [this, h2, h3, hzF, hF]
  refine ⟨h4, ?_⟩
  have h5 := abs_le_of_sub h4
  have h6 : |κ * (Real.arctan z - z)| ≤ κ * |z| * 0.0017 := by
    rw [abs_mul, abs_of_nonneg hκ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (kc_atan (hz.trans (by norm_num))) hκ
  linarith only [h5, h6, hzF, hF]

/-- **The error of the sum**, on real numbers. -/
theorem kc_sum {κ F H z c f0 fh ph x1 e s L1 L : ℝ} (hκ0 : 0 ≤ κ) (hF : 1 / 2 ^ 61 ≤ F)
    (hHF : κ * |H| ≤ 1.001 * F) (hH1 : |H| ≤ 0.0387)
    (hz : |z - H| ≤ 6 / 2 ^ 53 * |H| + 1 / 2 ^ 380)
    (hκ1 : κ ≤ 1) (hc : |c - κ * (Real.arctan z - z)| ≤ 0.08 / 2 ^ 53 * F) (hcb : |c| ≤ 0.002 * F)
    (hs : s + e = fh + ph) (he : |e| ≤ F / 2 ^ 45)
    (hx : |x1 - (f0 - fh + κ * H - ph)| ≤ 0.37 / 2 ^ 53 * F) (hxs : |x1| ≤ F / 2 ^ 40)
    (e2 : |L1 - (c + x1)| ≤ 1 / 2 ^ 53 * |c + x1| + 1.001 / 2 ^ 53 * |c| + 1 / 2 ^ 200)
    (e3 : |L - (L1 + e)| ≤ 1 / 9007199254740992 * |L1 + e| + 1 / 2 ^ 200) :
    |s + L - (f0 + κ * Real.arctan H)| ≤ 0.49 / 2 ^ 53 * F := by
  have hHa := abs_nonneg H
  have ka := abs_add_le c x1
  have kb := abs_add_le L1 e
  have hL1 : |L1| ≤ 0.0021 * F := by
    have := abs_le_of_sub e2; linarith only [this, ka, hcb, hxs, hF]
  have t : (6 : ℝ) / 2 ^ 53 * 0.0387 + 1 / 2 ^ 380 ≤ 1 / 2 ^ 50 := by norm_num
  have hzH : |z - H| ≤ 1 / 2 ^ 50 := by linarith only [hz, hH1, t]
  have hz1 : |z| ≤ 0.04 := by
    have := abs_le_of_sub hzH
    have t2 : (1 : ℝ) / 2 ^ 50 ≤ 0.001 := by norm_num
    linarith only [this, hH1, t2]
  have hX := kc_pert hz1 (hH1.trans (by norm_num)) (hzH.trans (by norm_num))
  have hX' : |κ * (Real.arctan z - Real.arctan H - (z - H))| ≤ 0.0251 / 2 ^ 53 * F := by
    rw [abs_mul, abs_of_nonneg hκ0]
    have k := mul_le_mul_of_nonneg_left (hX.trans (show _ ≤ 0.024 / 2 ^ 53 * |H| + 1 / 2 ^ 380 by
      linarith only [hz])) hκ0
    linarith only [k, hHF, hκ1, hF]
  have eq : s + L - (f0 + κ * Real.arctan H) = (L - (L1 + e)) + (L1 - (c + x1)) +
      (x1 - (f0 - fh + κ * H - ph)) + (c - κ * (Real.arctan z - z)) +
      κ * (Real.arctan z - Real.arctan H - (z - H)) := by linear_combination hs
  rw [eq]
  have k1 := abs_add_le ((L - (L1 + e)) + (L1 - (c + x1)) + (x1 - (f0 - fh + κ * H - ph)) +
    (c - κ * (Real.arctan z - z))) (κ * (Real.arctan z - Real.arctan H - (z - H)))
  have k2 := abs_add4 (L - (L1 + e)) (L1 - (c + x1)) (x1 - (f0 - fh + κ * H - ph))
    (c - κ * (Real.arctan z - z))
  linarith only [k1, k2, hX', hc, hx, e2, e3, ka, kb, hcb, hxs, hL1, he, hF]

end Mathri.Atan2.Row
