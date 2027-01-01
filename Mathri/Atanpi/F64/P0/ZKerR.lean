/-
The core of the binary64 `atanpi_p0` (`Mathri.Atanpi.ap64Q`) on real numbers, `κ = 1/π`:

* `zq_poly`: `h·Q`, `Q = RN(S·RN(S·C5 + C3) + K)`, is within `2^-51·|h|` of `κ·arctan h` for
  `|h| ≤ 1/250`;
* `zq_real`: `Th + RN(zh·Q + Tl)` is within `2^-55` of `κ·arctan Q'`, relative, for the table point
  `t` next to `Q'`;
* `zq_big`: beyond the table, `1/2 + RN(X)`, `X ≈ κ·arctan(RN(-1/Q'))`;
* `zq_real0`: below the table, `Q'·K + RN(T·P + RN(Q'·Kl))` likewise.

`RN` stands for any rounding within `|z|/2^52 + 2^-200` of `z`: to nearest (`zq_rn`), or in a directed
mode (`zq_dir`, for `Mathri.Atanpi.F64.AnyMode.TabSpec`).
-/
module

public import Mathri.F64.Err
import Mathri.Real.Atan
import Mathri.Atan.F64.CR.XKerR

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan

set_option exponentiation.threshold 2000

/-- The error of rounding to nearest. -/
theorem zq_rn {x z : ℝ} (h : |x - z| ≤ u * |z| + η) : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 200 := by
  have := weaken_η h
  linarith only [this, abs_nonneg z]

/-- The error of rounding in any mode. -/
theorem zq_dir {x z : ℝ} (h : |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 200 :=
  h.trans (add_le_add le_rfl (by norm_num))

private theorem zq_ser {h : ℝ} (hh : |h| ≤ 1 / 250) :
    |Real.arctan h - h * (1 + h * h * (-1 / 3 + h * h * (1 / 5)))| ≤ 7 / 10 * (|h| / 2 ^ 50) := by
  have e := Mathri.Real.atan_series_err (show |h| < 1 by linarith only [hh]) 4
  have hsum : ∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1) =
      h * (1 + h * h * (-1 / 3 + h * h * (1 / 5))) - h * ((h * h) ^ 3 / 7) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [hsum] at e
  have hs0 : 0 ≤ h * h := mul_self_nonneg h
  have hs1 : h * h ≤ 1 / 62500 := by
    rw [← abs_mul_abs_self h]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h0 := abs_nonneg h
  have h3 : (h * h) ^ 3 ≤ (1 / 62500) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
  have h4 : (h * h) ^ 4 ≤ (1 / 62500) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
  have e2 : |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| / 2 ^ 60 := by
    rw [sq, div_le_iff₀ (by linarith only [hs1])]
    have k1 := mul_le_mul_of_nonneg_left h4 h0
    have k2 := mul_le_mul_of_nonneg_left hs1 h0
    linarith only [k1, k2, h0]
  have e3 : |h * ((h * h) ^ 3 / 7)| ≤ |h| * ((1 / 62500) ^ 3 / 7) := by
    rw [abs_mul, abs_of_nonneg (a := (h * h) ^ 3 / 7) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h3]) h0
  rw [show Real.arctan h - h * (1 + h * h * (-1 / 3 + h * h * (1 / 5))) =
    (Real.arctan h - (h * (1 + h * h * (-1 / 3 + h * h * (1 / 5))) - h * ((h * h) ^ 3 / 7))) -
      h * ((h * h) ^ 3 / 7) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [e, e2, e3, h0]

/-- **The polynomial** `Q` of the table branch, `arctan(h)/π ≈ h·Q`. -/
theorem zq_poly {κ h S C3 C5 K a5 Q : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hh : |h| ≤ 1 / 250) (hc3 : |C3 - κ * (-1 / 3)| ≤ 1 / 2 ^ 55)
    (hc5 : |C5 - κ * (1 / 5)| ≤ 1 / 2 ^ 55) (hK : |K - κ| ≤ 1 / 2 ^ 53)
    (eS : |S - h * h| ≤ |h * h| / 2 ^ 52 + 1 / 2 ^ 200) (e5 : |a5 - (S * C5 + C3)| ≤ |S * C5 + C3| / 2 ^ 52 + 1 / 2 ^ 200)
    (eQ : |Q - (S * a5 + K)| ≤ |S * a5 + K| / 2 ^ 52 + 1 / 2 ^ 200) :
    |h * Q - κ * Real.arctan h| ≤ |h| / 2 ^ 51 ∧ |Q| ≤ 1 / 3 := by
  have hser := zq_ser hh
  have hs0 : 0 ≤ h * h := mul_self_nonneg h
  have hs1 : h * h ≤ 1 / 62500 := by
    rw [← abs_mul_abs_self h]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  set s := h * h
  have hsa : |s| = s := abs_of_nonneg hs0
  rw [hsa] at eS
  have hS : |S - s| ≤ 1 / 2 ^ 67 := by linarith only [eS, hs1]
  have hs' : |s| ≤ 1 / 62500 := hsa.trans_le hs1
  have hSb : |S| ≤ 1 / 60000 := by have := abs_le_of_sub hS; linarith only [this, hs']
  have b5 : |κ * (1 / 5)| ≤ 1 / 15 := by rw [abs_le]; constructor <;> linarith only [hκ0, hκ1]
  have b3 : |κ * (-1 / 3)| ≤ 1 / 9 := by rw [abs_le]; constructor <;> linarith only [hκ0, hκ1]
  have bC5 : |C5| ≤ 1 / 14 := by have := abs_le_of_sub hc5; linarith only [this, b5]
  -- `a5`
  have k1 := err_mul hS hc5 hs' bC5
  have k2 : |S * C5| ≤ 1 / 60000 * (1 / 14) := pm hSb bC5
  have bC3 : |C3| ≤ 1 / 8 := by have := abs_le_of_sub hc3; linarith only [this, b3]
  have k3 := abs_add_le (S * C5) C3
  have ha : |a5 - (s * (κ * (1 / 5)) + κ * (-1 / 3))| ≤ 1 / 2 ^ 53 := by
    rw [show a5 - (s * (κ * (1 / 5)) + κ * (-1 / 3)) = (a5 - (S * C5 + C3)) +
      (S * C5 - s * (κ * (1 / 5))) + (C3 - κ * (-1 / 3)) by ring]
    have := abs_add_three (a5 - (S * C5 + C3)) (S * C5 - s * (κ * (1 / 5))) (C3 - κ * (-1 / 3))
    linarith only [this, e5, k1, k2, k3, bC3, hc3]
  have ba : |a5| ≤ 1 / 7 := by
    have := abs_le_of_sub e5; linarith only [this, k2, k3, bC3]
  -- `Q`
  have k4 := err_mul hS ha hs' ba
  have k5 : |S * a5| ≤ 1 / 60000 * (1 / 7) := pm hSb ba
  have bK : |K| ≤ 320 / 1000 := by
    have := abs_le_of_sub hK; rw [abs_of_pos (by linarith only [hκ0] : 0 < κ)] at this
    linarith only [this, hκ1]
  have k6 := abs_add_le (S * a5) K
  have hQ : |Q - (s * (s * (κ * (1 / 5)) + κ * (-1 / 3)) + κ)| ≤ 1 / 2 ^ 52 := by
    rw [show Q - (s * (s * (κ * (1 / 5)) + κ * (-1 / 3)) + κ) = (Q - (S * a5 + K)) +
      (S * a5 - s * (s * (κ * (1 / 5)) + κ * (-1 / 3))) + (K - κ) by ring]
    have := abs_add_three (Q - (S * a5 + K)) (S * a5 - s * (s * (κ * (1 / 5)) + κ * (-1 / 3))) (K - κ)
    linarith only [this, eQ, k4, k5, k6, bK, hK]
  refine ⟨?_, by have := abs_le_of_sub eQ; linarith only [this, k5, k6, bK]⟩
  have m1 := pm (le_refl |h|) hQ
  have m2 : |κ * (Real.arctan h - h * (1 + s * (-1 / 3 + s * (1 / 5))))| ≤
      319 / 1000 * (7 / 10 * (|h| / 2 ^ 50)) :=
    pm (by rw [abs_of_pos (by linarith only [hκ0])]; exact hκ1) hser
  rw [show h * Q - κ * Real.arctan h = h * (Q - (s * (s * (κ * (1 / 5)) + κ * (-1 / 3)) + κ)) -
    κ * (Real.arctan h - h * (1 + s * (-1 / 3 + s * (1 / 5)))) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [m1, m2, abs_nonneg h]

/-- **The table branch** before its last rounding, on a sum `X ≈ κ·arctan zh + Tl`. -/
theorem zq_realX {κ Q t Th Tl zh X r : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hQ0 : 129 / 32768 ≤ Q) (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t * κ| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hX0 : |X - (κ * Real.arctan zh + Tl)| ≤ |zh| / 2 ^ 51 + 1 / 2 ^ 100)
    (hXb : |X| ≤ |zh| / 2 + 2 * |Tl| + 1 / 2 ^ 100)
    (er : |r - X| ≤ |X| / 2 ^ 52 + 1 / 2 ^ 200) (hz1 : |zh| ≤ 1 / 127) :
    |Th + r - Real.arctan Q * κ| ≤ Real.arctan Q * κ / 2 ^ 55 := by
  have hq0 : 0 < Q := by linarith only [hQ0]
  obtain ⟨hHA, hH1⟩ := kx_Hb hq0 hQt
  have ht0 : 0 < t := by have := (abs_le.1 hQt).2; linarith only [hq0, this]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  have hA0 : 1 / 2 ^ 9 ≤ Real.arctan Q := by
    refine le_trans ?_ (Real.arctan_strictMono.monotone hQ0)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  set H := (Q - t) / (1 + Q * t)
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t
  have hHA' : |H| ≤ A * (33 / 4096) := by linarith only [hHA]
  have hzh : |zh| ≤ A * (34 / 4096) := by
    have := abs_le_of_sub hz; linarith only [this, hHA', hA0]
  have hX := kx_atan_pert hz1 (show |H| ≤ 1 / 250 by linarith only [hH1])
    (show |zh - H| ≤ 1 / 2 ^ 40 by linarith only [hz, hH1])
  have hX' : |Real.arctan zh - Real.arctan H| ≤ |zh - H| * (1 + 1 / 2 ^ 14) := by
    have := abs_add_le (Real.arctan zh - Real.arctan H - (zh - H)) (zh - H)
    rw [sub_add_cancel] at this; linarith only [this, hX]
  have x1 : |κ * (Real.arctan zh - Real.arctan H)| ≤ 319 / 1000 * (|zh - H| * (1 + 1 / 2 ^ 14)) :=
    pm (by rw [abs_of_pos (by linarith only [hκ0])]; exact hκ1) hX'
  have hθA' : θ ≤ 2 * A := by
    have k := abs_le.1 (Mathri.Real.abs_arctan_le H)
    linarith only [hsub, k.1, hHA', hA0]
  have hAκ : A * (318 / 1000) ≤ A * κ := mul_le_mul_of_nonneg_left hκ0 (by linarith only [hA0])
  rw [show Th + r - A * κ = (r - X) + (X - (κ * Real.arctan zh + Tl)) +
    (Th + Tl - θ * κ) + κ * (Real.arctan zh - Real.arctan H) by
      rw [hAd, show Real.arctan Q = θ + Real.arctan H by rw [← hsub]; ring]; ring]
  have := abs_add4 (r - X) (X - (κ * Real.arctan zh + Tl)) (Th + Tl - θ * κ)
    (κ * (Real.arctan zh - Real.arctan H))
  linarith only [this, er, hX0, hXb, hTab, x1, hTl, hzh, hz, hHA', hθA', hAκ, hA0]

/-- **The table branch** before its last rounding. -/
theorem zq_real {κ Q t Th Tl zh q r : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hQ0 : 129 / 32768 ≤ Q) (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t * κ| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz : |zh - (Q - t) / (1 + Q * t)| ≤ |(Q - t) / (1 + Q * t)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hq : |zh * q - κ * Real.arctan zh| ≤ |zh| / 2 ^ 51) (hqb : |q| ≤ 1 / 3)
    (er : |r - (zh * q + Tl)| ≤ |zh * q + Tl| / 2 ^ 52 + 1 / 2 ^ 200) (hz1 : |zh| ≤ 1 / 127) :
    |Th + r - Real.arctan Q * κ| ≤ Real.arctan Q * κ / 2 ^ 55 := by
  refine zq_realX hκ0 hκ1 hQ0 hQt hTab hTl hz ?_ ?_ er hz1
  · rw [show zh * q + Tl - (κ * Real.arctan zh + Tl) = zh * q - κ * Real.arctan zh by ring]
    linarith only [hq]
  · have := pm (le_refl |zh|) hqb
    linarith only [abs_add_le (zh * q) Tl, this, abs_nonneg zh, abs_nonneg Tl]

/-- **Beyond the table**, `255 ≤ Q`, on `X ≈ κ·arctan zh`, `zh ≈ -1/Q`. -/
theorem zq_big {κ Q zh X r : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hκ : κ * (Real.pi / 2) = 1 / 2) (hQ : 255 ≤ Q) (hz : |zh - -1 / Q| ≤ |-1 / Q| / 2 ^ 52 + 1 / 2 ^ 200)
    (hX0 : |X - κ * Real.arctan zh| ≤ |zh| / 2 ^ 51 + 1 / 2 ^ 100)
    (hXb : |X| ≤ |zh| / 2 + 1 / 2 ^ 100) (er : |r - X| ≤ |X| / 2 ^ 52 + 1 / 2 ^ 200) :
    |1 / 2 + r - Real.arctan Q * κ| ≤ Real.arctan Q * κ / 2 ^ 55 := by
  have hq0 : 0 < Q := by linarith only [hQ]
  have hH : |-1 / Q| ≤ 1 / 255 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hq0]
    exact one_div_le_one_div_of_le (by norm_num) hQ
  have hzh : |zh| ≤ 1 / 254 := by have := abs_le_of_sub hz; linarith only [this, hH]
  have e : Real.arctan (-1 / Q) = -(Real.pi / 2 - Real.arctan Q) := by
    rw [show -1 / Q = -Q⁻¹ by rw [neg_div, one_div], Real.arctan_neg, Real.arctan_inv_of_pos hq0]
  have hX := kx_atan_pert (show |zh| ≤ 1 / 127 by linarith only [hzh])
    (show |-1 / Q| ≤ 1 / 250 by linarith only [hH])
    (show |zh - -1 / Q| ≤ 1 / 2 ^ 40 by linarith only [hz, hH])
  have hX' : |Real.arctan zh - Real.arctan (-1 / Q)| ≤ |zh - -1 / Q| * (1 + 1 / 2 ^ 14) := by
    have := abs_add_le (Real.arctan zh - Real.arctan (-1 / Q) - (zh - -1 / Q)) (zh - -1 / Q)
    rw [sub_add_cancel] at this; linarith only [this, hX]
  have x1 : |κ * (Real.arctan zh - Real.arctan (-1 / Q))| ≤
      319 / 1000 * (|zh - -1 / Q| * (1 + 1 / 2 ^ 14)) :=
    pm (by rw [abs_of_pos (by linarith only [hκ0])]; exact hκ1) hX'
  have eA : 1 / 2 + r - Real.arctan Q * κ = (r - X) + (X - κ * Real.arctan zh) +
      κ * (Real.arctan zh - Real.arctan (-1 / Q)) := by
    rw [e, ← hκ]; ring
  have hA : 1 / 4 ≤ Real.arctan Q * κ := by
    have h1 : Real.pi / 4 ≤ Real.arctan Q := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by linarith only [hQ])
    have := mul_le_mul_of_nonneg_right h1 (by linarith only [hκ0] : 0 ≤ κ)
    linarith only [this, hκ]
  rw [eA]
  have := abs_add_three (r - X) (X - κ * Real.arctan zh)
    (κ * (Real.arctan zh - Real.arctan (-1 / Q)))
  linarith only [this, er, hX0, hXb, hzh, x1, hz, hH, hA]

/-- **Below the table** before the last rounding, `Q ≤ 1/252`. -/
theorem zq_real0 {κ K Kl Q c m L : ℝ} (hκ0 : 318 / 1000 ≤ κ)
    (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100) (hKl : |Kl| ≤ 1 / 2 ^ 54) (hQ0 : 1 / 2 ^ 80 ≤ Q)
    (hQ1 : Q ≤ 1 / 252)
    (hc : |c - κ * (Real.arctan Q - Q)| ≤ |Q| * (Q * Q) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |Q| * (Q * Q) * (3335 / 10000) + 1 / 2 ^ 190)
    (em : |m - Q * Kl| ≤ |Q * Kl| / 2 ^ 52 + 1 / 2 ^ 200) (eL : |L - (c + m)| ≤ |c + m| / 2 ^ 52 + 1 / 2 ^ 200) :
    |Q * K + L - Real.arctan Q * κ| ≤ Real.arctan Q * κ / 2 ^ 55 := by
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  rw [abs_of_pos hq0] at hc hcb
  have hqq : Q * Q ≤ 1 / 252 * (1 / 252) := mul_le_mul hQ1 hQ1 hq0.le (by norm_num)
  have h3 : Q * (Q * Q) ≤ Q * (1 / 252 * (1 / 252)) := mul_le_mul_of_nonneg_left hqq hq0.le
  have hA : Q * (99 / 100) ≤ Real.arctan Q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hqq, hq0]
  have hAκ : Q * (314 / 1000) ≤ Real.arctan Q * κ := by
    have := mul_le_mul hA hκ0 (by norm_num) (by linarith only [hA, hq0])
    linarith only [this, hq0]
  have hQa : |Q| ≤ Q := (abs_of_pos hq0).le
  have b1 : |Q * Kl| ≤ Q * (1 / 2 ^ 54) := pm hQa hKl
  have bm := abs_le_of_sub em
  have k1 := abs_add_le c m
  have x3 : |Q * (K + Kl - κ)| ≤ Q * (1 / 2 ^ 100) := pm hQa hK
  rw [show Q * K + L - Real.arctan Q * κ = (L - (c + m)) + (m - Q * Kl) +
    (c - κ * (Real.arctan Q - Q)) + Q * (K + Kl - κ) by ring]
  have := abs_add4 (L - (c + m)) (m - Q * Kl) (c - κ * (Real.arctan Q - Q)) (Q * (K + Kl - κ))
  linarith only [this, eL, em, hc, hcb, h3, b1, bm, k1, x3, hAκ, hQ0]

end Mathri.Atanpi
