/-
Error lemmas of the main path of the binary64 `log10p1` (`Mathri.Log10p1.mainT_spec`), on real
numbers: `main_real` sums the kernel's error, the roundings of the tail and `c`'s against
`log(1 + ε)`, to `80·2^-69·|F|`, and bounds the tail by `2^-11·|F|`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathri.F64.Ops
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64

set_option exponentiation.threshold 2000

/-- A product of two bounded factors. -/
theorem pm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- The real core of the main path. -/
theorem main_real {Λ c10 y F ε c h l LH LL C1h rh a1 t q m P tl : ℝ}
    (hΛ : 30102 / 100000 < Λ) (hΛ' : Λ < 30104 / 100000)
    (hc10 : 4342944819 / 10 ^ 10 < c10) (hc10' : c10 < 4342944820 / 10 ^ 10)
    (hF : F = Λ * y + c10 * Real.log (1 + ε)) (hF0 : 1 / 2 ^ 32 ≤ |F|)
    (hε : |ε| ≤ 1 / 2 ^ 52) (hη0 : η ≤ 1 / 2 ^ 1000)
    (hLHLL : |LH + LL - Λ| ≤ 1 / 2 ^ 108) (hLL : |LL| ≤ 1 / 2 ^ 58)
    (hLH : |LH| ≤ 31 / 100) (hC1h : |C1h - c10| ≤ 1 / 2 ^ 56) (hC1h' : |C1h| ≤ 44 / 100)
    (hk : |h + l - y| ≤ 37 / 2 ^ 69 * |y|) (hl : |l| ≤ 1 / 2 ^ 12 * |y|)
    (ec : |c - ε| ≤ 1 / 2 ^ 53 * |ε| + η)
    (erh : |rh - h * LH| ≤ 1 / 2 ^ 53 * |h * LH| + η)
    (ea1 : |a1 - h * LL| ≤ 1 / 2 ^ 53 * |h * LL| + η)
    (et : |t - ((h * LH - rh) + a1)| ≤ 1 / 2 ^ 53 * |(h * LH - rh) + a1| + η)
    (eq : |q - c * C1h| ≤ 1 / 2 ^ 53 * |c * C1h| + η)
    (em : |m - (t + q)| ≤ 1 / 2 ^ 53 * |t + q| + η)
    (eP : |P - l * LH| ≤ 1 / 2 ^ 53 * |l * LH| + η)
    (etl : |tl - (P + m)| ≤ 1 / 2 ^ 53 * |P + m| + η) :
    |rh + tl - F| ≤ 80 / 2 ^ 69 * |F| ∧ |tl| ≤ |F| / 2 ^ 11 := by
  set Y := |y| with hY
  set Φ := |F| with hΦ
  have hY0 : 0 ≤ Y := abs_nonneg y
  have hη : η ≤ 1 / 2 ^ 140 := hη0.trans (by norm_num)
  have hηΦ : η ≤ Φ / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 2 ^ 32 / 2 ^ 100 := by norm_num
    linarith only [hη, this, div_le_div_of_nonneg_right hF0 (by norm_num : (0 : ℝ) ≤ 2 ^ 100)]
  -- `log(1 + ε)`
  have hlog := Mathri.Real.log_one_add_taylor (w := ε) (by linarith only [hε]) 1
  simp only [Finset.sum_range_one] at hlog
  norm_num at hlog
  have hε2 : |ε| ^ 2 / (1 - |ε|) ≤ 1 / 2 ^ 103 := by
    rw [div_le_iff₀ (by linarith only [hε])]
    nlinarith only [hε, abs_nonneg ε]
  rw [← sq_abs] at hlog
  have hlε : |Real.log (1 + ε) - ε| ≤ 1 / 2 ^ 103 := hlog.trans hε2
  have hlε1 : |Real.log (1 + ε)| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + ε)) ε; linarith only [this, hlε, hε]
  have hδ : |c10 * Real.log (1 + ε)| ≤ 1 / 2 ^ 52 := by
    have := pm (show |c10| ≤ 1 / 2 by rw [abs_of_pos (by linarith only [hc10])]; linarith only [hc10'])
      hlε1
    linarith only [this]
  -- `Y` against `Φ`
  have hΛY : Λ * Y ≤ Φ + 1 / 2 ^ 52 := by
    have e : |Λ * y| = Λ * Y := by rw [abs_mul, abs_of_pos (by linarith only [hΛ])]
    have := abs_sub (F) (c10 * Real.log (1 + ε))
    rw [show F - c10 * Real.log (1 + ε) = Λ * y by rw [hF]; ring, e] at this
    linarith only [this, hδ]
  have hΦ52 : 1 / 2 ^ 52 ≤ Φ / 2 ^ 20 := by
    have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 32 / 2 ^ 20 := by norm_num
    linarith only [this, div_le_div_of_nonneg_right hF0 (by norm_num : (0 : ℝ) ≤ 2 ^ 20)]
  have hYΦ : Y ≤ 33223 / 10000 * Φ := by nlinarith only [hΛY, hΛ, hΦ52, hY0, hF0]
  have hΛYΦ : Λ * Y ≤ (1 + 1 / 2 ^ 20) * Φ := by linarith only [hΛY, hΦ52]
  have hYlo : Φ ≤ Y := by
    have e : |Λ * y| = Λ * Y := by rw [abs_mul, abs_of_pos (by linarith only [hΛ])]
    have := abs_add_le (Λ * y) (c10 * Real.log (1 + ε))
    rw [← hF, e] at this
    nlinarith only [this, hδ, hΦ52, hΛ', hY0, hF0]
  have hηY : η ≤ Y / 2 ^ 100 := by linarith only [hηΦ, hYlo]
  -- the factors
  have bh : |h| ≤ 10003 / 10000 * Y := by
    have := abs_sub_abs_le_abs_sub h (-(l - (h + l - y)) + y)
    have k1 := abs_add_le (-(l - (h + l - y))) y
    have k2 := abs_sub l (h + l - y)
    rw [abs_neg] at k1
    rw [show h - (-(l - (h + l - y)) + y) = 0 by ring, abs_zero] at this
    nlinarith only [this, k1, k2, hk, hl, hY0]
  have bLHΛ : |LH - Λ| ≤ 1 / 2 ^ 58 + 1 / 2 ^ 108 := by
    have := abs_sub (LH + LL - Λ) LL
    rw [show LH + LL - Λ - LL = LH - Λ by ring] at this
    linarith only [this, hLHLL, hLL]
  have bhLH : |h * LH| ≤ 10003 / 10000 * Y * (31 / 100) := pm bh hLH
  have bhLL : |h * LL| ≤ 10003 / 10000 * Y * (1 / 2 ^ 58) := pm bh hLL
  have blLH : |l * LH| ≤ 1 / 2 ^ 12 * Y * (31 / 100) := pm hl hLH
  have blLH' : |l * LH| ≤ (1 / 2 ^ 12 * Y) * (Λ + 1 / 2 ^ 57) := by
    have : |LH| ≤ Λ + 1 / 2 ^ 57 := by
      have := abs_add_le (LH - Λ) Λ
      rw [show LH - Λ + Λ = LH by ring, abs_of_pos (show (0 : ℝ) < Λ by linarith only [hΛ])] at this
      linarith only [this, bLHΛ]
    exact pm hl this
  -- the roundings, bounded
  have be0 : |h * LH - rh| ≤ 1 / 2 ^ 53 * (10003 / 10000 * Y * (31 / 100)) + η := by
    rw [abs_sub_comm]; nlinarith only [erh, bhLH]
  have ba1 : |a1| ≤ 2 * (10003 / 10000 * Y * (1 / 2 ^ 58)) + η := by
    have := abs_sub_abs_le_abs_sub a1 (h * LL); nlinarith only [this, ea1, bhLL, hY0]
  have b0a : |(h * LH - rh) + a1| ≤ Y / 2 ^ 50 + 2 * η := by
    have := abs_add_le (h * LH - rh) a1; nlinarith only [this, be0, ba1, hY0]
  have bt : |t| ≤ Y / 2 ^ 49 + 4 * η := by
    have := abs_sub_abs_le_abs_sub t ((h * LH - rh) + a1); nlinarith only [this, et, b0a, hY0, hη]
  have bc : |c| ≤ 2 / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub c ε; nlinarith only [this, ec, hε, hη]
  have bcC : |c * C1h| ≤ 2 / 2 ^ 52 * (44 / 100) := pm bc hC1h'
  have bq : |q| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub q (c * C1h); nlinarith only [this, eq, bcC, hη]
  have btq : |t + q| ≤ Y / 2 ^ 49 + 4 * η + 1 / 2 ^ 51 := by
    have := abs_add_le t q; linarith only [this, bt, bq]
  have bm : |m| ≤ 2 * (Y / 2 ^ 49 + 4 * η + 1 / 2 ^ 51) := by
    have := abs_sub_abs_le_abs_sub m (t + q); nlinarith only [this, em, btq, hY0, hη]
  have bP : |P| ≤ 2 * (1 / 2 ^ 12 * Y * (31 / 100)) := by
    have := abs_sub_abs_le_abs_sub P (l * LH); nlinarith only [this, eP, blLH, hY0, hηY]
  have bPm : |P + m| ≤ |l * LH| * (1 + 1 / 2 ^ 52) + 2 * (Y / 2 ^ 49 + 4 * η + 1 / 2 ^ 51) + η := by
    have := abs_add_le P m
    have k := abs_sub_abs_le_abs_sub P (l * LH)
    nlinarith only [this, k, eP, bm, abs_nonneg (l * LH)]
  -- the identity
  have key : rh + tl - F = (tl - (P + m)) + (P - l * LH) + (m - (t + q)) +
      (t - ((h * LH - rh) + a1)) + (a1 - h * LL) + (q - c * C1h) + h * (LH + LL - Λ) +
      l * (LH - Λ) + Λ * (h + l - y) + ((c - ε) * C1h + ε * (C1h - c10) -
        c10 * (Real.log (1 + ε) - ε)) := by rw [hF]; ring
  have u1 : |h * (LH + LL - Λ)| ≤ 10003 / 10000 * Y * (1 / 2 ^ 108) := pm bh hLHLL
  have u2 : |l * (LH - Λ)| ≤ 1 / 2 ^ 12 * Y * (1 / 2 ^ 58 + 1 / 2 ^ 108) := pm hl bLHΛ
  have u3 : |Λ * (h + l - y)| ≤ 30104 / 100000 * (37 / 2 ^ 69 * Y) :=
    pm (by rw [abs_of_pos (by linarith only [hΛ])]; linarith only [hΛ']) hk
  have u3' : Λ * (37 / 2 ^ 69 * Y) ≤ 37 / 2 ^ 69 * ((1 + 1 / 2 ^ 20) * Φ) := by
    nlinarith only [hΛYΦ]
  have u3'' : |Λ * (h + l - y)| ≤ 37 / 2 ^ 69 * ((1 + 1 / 2 ^ 20) * Φ) := by
    rw [abs_mul, abs_of_pos (by linarith only [hΛ])]
    exact (mul_le_mul_of_nonneg_left hk (by linarith only [hΛ])).trans u3'
  have u4 : |(c - ε) * C1h| ≤ (1 / 2 ^ 53 * (1 / 2 ^ 52) + η) * (44 / 100) :=
    pm (by nlinarith only [ec, hε]) hC1h'
  have u5 : |ε * (C1h - c10)| ≤ 1 / 2 ^ 52 * (1 / 2 ^ 56) := pm hε hC1h
  have u6 : |c10 * (Real.log (1 + ε) - ε)| ≤ 1 / 2 * (1 / 2 ^ 103) :=
    pm (by rw [abs_of_pos (by linarith only [hc10])]; linarith only [hc10']) hlε
  have u7 : |(c - ε) * C1h + ε * (C1h - c10) - c10 * (Real.log (1 + ε) - ε)| ≤
      (1 / 2 ^ 53 * (1 / 2 ^ 52) + η) * (44 / 100) + 1 / 2 ^ 52 * (1 / 2 ^ 56) +
        1 / 2 * (1 / 2 ^ 103) := by
    have := abs_add_le ((c - ε) * C1h) (ε * (C1h - c10))
    have := abs_sub ((c - ε) * C1h + ε * (C1h - c10)) (c10 * (Real.log (1 + ε) - ε))
    linarith only [this, ‹|(c - ε) * C1h + ε * (C1h - c10)| ≤ _›, u4, u5, u6]
  have r1 : |tl - (P + m)| ≤ 1 / 2 ^ 53 * (|l * LH| * (1 + 1 / 2 ^ 52) +
      2 * (Y / 2 ^ 49 + 4 * η + 1 / 2 ^ 51) + η) + η := by nlinarith only [etl, bPm]
  have r2 : |P - l * LH| ≤ 1 / 2 ^ 53 * |l * LH| + η := eP
  have r3 : |m - (t + q)| ≤ 1 / 2 ^ 53 * (Y / 2 ^ 49 + 4 * η + 1 / 2 ^ 51) + η := by
    nlinarith only [em, btq]
  have r4 : |t - ((h * LH - rh) + a1)| ≤ 1 / 2 ^ 53 * (Y / 2 ^ 50 + 2 * η) + η := by
    nlinarith only [et, b0a]
  have r5 : |a1 - h * LL| ≤ 1 / 2 ^ 53 * (10003 / 10000 * Y * (1 / 2 ^ 58)) + η := by
    nlinarith only [ea1, bhLL]
  have r6 : |q - c * C1h| ≤ 1 / 2 ^ 53 * (2 / 2 ^ 52 * (44 / 100)) + η := by
    nlinarith only [eq, bcC]
  have hlL : |l * LH| ≤ 1 / 2 ^ 12 * ((1 + 1 / 2 ^ 20) * Φ) * (1 + 1 / 2 ^ 50) := by
    have k : (1 / 2 ^ 12 * Y) * (Λ + 1 / 2 ^ 57) ≤
        1 / 2 ^ 12 * (Λ * Y) * (1 + 1 / 2 ^ 50) := by nlinarith only [hΛ, hY0]
    nlinarith only [blLH', k, hΛYΦ]
  have s := abs_add_le (tl - (P + m)) (P - l * LH)
  have s2 := abs_add_le ((tl - (P + m)) + (P - l * LH)) (m - (t + q))
  have s3 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q))) (t - ((h * LH - rh) + a1))
  have s4 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q)) + (t - ((h * LH - rh) + a1)))
    (a1 - h * LL)
  have s5 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q)) + (t - ((h * LH - rh) + a1)) +
    (a1 - h * LL)) (q - c * C1h)
  have s6 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q)) + (t - ((h * LH - rh) + a1)) +
    (a1 - h * LL) + (q - c * C1h)) (h * (LH + LL - Λ))
  have s7 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q)) + (t - ((h * LH - rh) + a1)) +
    (a1 - h * LL) + (q - c * C1h) + h * (LH + LL - Λ)) (l * (LH - Λ))
  have s8 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q)) + (t - ((h * LH - rh) + a1)) +
    (a1 - h * LL) + (q - c * C1h) + h * (LH + LL - Λ) + l * (LH - Λ)) (Λ * (h + l - y))
  have s9 := abs_add_le ((tl - (P + m)) + (P - l * LH) + (m - (t + q)) + (t - ((h * LH - rh) + a1)) +
    (a1 - h * LL) + (q - c * C1h) + h * (LH + LL - Λ) + l * (LH - Λ) + Λ * (h + l - y))
    ((c - ε) * C1h + ε * (C1h - c10) - c10 * (Real.log (1 + ε) - ε))
  rw [← key] at s9
  have hsm : 1 / 2 ^ 51 ≤ Φ / 2 ^ 19 := by linarith only [hΦ52]
  have hYc : Y ≤ 33223 / 10000 * Φ := hYΦ
  have u1' : 10003 / 10000 * Y * (1 / 2 ^ 108) ≤ 10003 / 10000 * (33223 / 10000 * Φ) * (1 / 2 ^ 108) := by
    nlinarith only [hYc]
  have u2' : 1 / 2 ^ 12 * Y * (1 / 2 ^ 58 + 1 / 2 ^ 108) ≤
      1 / 2 ^ 12 * (33223 / 10000 * Φ) * (1 / 2 ^ 58 + 1 / 2 ^ 108) := by nlinarith only [hYc]
  have r1' : 1 / 2 ^ 53 * (|l * LH| * (1 + 1 / 2 ^ 52)) ≤
      1 / 2 ^ 53 * (1 / 2 ^ 12 * ((1 + 1 / 2 ^ 20) * Φ) * (1 + 1 / 2 ^ 50) * (1 + 1 / 2 ^ 52)) := by
    nlinarith only [hlL]
  have r2' : 1 / 2 ^ 53 * |l * LH| ≤
      1 / 2 ^ 53 * (1 / 2 ^ 12 * ((1 + 1 / 2 ^ 20) * Φ) * (1 + 1 / 2 ^ 50)) := by nlinarith only [hlL]
  have hηΦ' : η ≤ Φ / 2 ^ 100 := hηΦ
  constructor
  · linarith only [s, s2, s3, s4, s5, s6, s7, s8, s9, u1, u2, u3'', u7, r1, r2, r3, r4, r5, r6,
      u1', u2', r1', r2', hYc, hηΦ', hsm, hΦ52, hF0, hY0]
  · have := abs_sub_abs_le_abs_sub tl (P + m)
    nlinarith only [this, r1, bPm, hlL, hYc, hηΦ, hsm, hF0, hY0, abs_nonneg (l * LH)]

end Mathri.Log10p1

