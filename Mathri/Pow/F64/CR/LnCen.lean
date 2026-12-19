/-
**The center of Ziv's test of `pow_cr`'s fast path**, on real numbers (`Mathri.Pow.F64.LnCR.pzE`).

With `t = 2^k·h` from the table, `g = 2^(j/256)/h ≈ 1 + tr` and `δ = th + tl - X`,
`2^X = t·g·2^(r + tl)·2^-δ`, so `Λ = 2^X/t - 1` is what `q` approximates:

* `pzCenter`: `Λ` within `0.52·2^-62 + 1.04·2^-65·|X|` of `r²·P + r·E1 + c`, from one hypothesis
  per rounded operation;
* `pzZivReal`: the two `q`s of the test, `c ∓ E` carried through `fma(r, E1, ·)` and
  `fma(r², P, ·)`, straddle `Λ` once `E ≥ 1.624·2^-62 + 1.124·2^-65·|X|`.
-/
module

public import Mathri.Pow.F64.P0.LnExp
import Mathri.Pow.F64.CR.LnTay
import Mathri.Pow.F64.Kernel
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Ln (qE1 qE2 qE3 qE4 qE5)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 4000000 in
/-- The center without roundings: `g·2^(r + tl)·2^-δ - 1` against its Taylor polynomial `C0`. -/
private theorem pzAnal {r tl tr g δ Θ : ℝ}
    (hr : |r| ≤ 1 / 512) (htr : |tr| ≤ 1 / 2 ^ 53)
    (htl : |tl| ≤ 104 / 100 / 2 ^ 47 * Θ + 1 / 2 ^ 150) (htl' : |tl| ≤ 1 / 2 ^ 36)
    (hδ : |δ| ≤ 111 / 100 / 2 ^ 65 * Θ + 1 / 2 ^ 150) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ 1014)
    (hg : |g - (1 + tr)| ≤ (1 + tr) / 2 ^ 64) :
    |g * (2 : ℝ) ^ (r + tl) * (2 : ℝ) ^ (-δ) - 1 - (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2)) + r * qE1 + ((tr * r + tl) * (r * (2 * qE2) + qE1) + tr))| ≤
      51 / 100 / 2 ^ 62 + 96 / 100 / 2 ^ 65 * Θ := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := pzCoef
  have hκ1 := Mathri.Real.log2_gt
  have hκ2 := Mathri.Real.log2_lt
  have hra := abs_nonneg r
  have htla := abs_nonneg tl
  have htra := abs_nonneg tr
  have hδa := abs_nonneg δ
  -- powers of `r`
  have hr2 : |r| ^ 2 ≤ (1 / 512) ^ 2 := pow_le_pow_left₀ hra hr 2
  have hr3 : |r| ^ 3 ≤ (1 / 512) ^ 3 := pow_le_pow_left₀ hra hr 3
  have hr4 : |r| ^ 4 ≤ (1 / 512) ^ 4 := pow_le_pow_left₀ hra hr 4
  have hr5 : |r| ^ 5 ≤ (1 / 512) ^ 5 := pow_le_pow_left₀ hra hr 5
  have hrr : |r * r| ≤ (1 / 512) ^ 2 := by rw [← sq, abs_pow]; exact hr2
  have p2 : |(qE2 : ℝ) * r ^ 2| ≤ 2403 / 10000 * (1 / 512) ^ 2 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c2 hr2 (by positivity) (by norm_num)
  have p3 : |(qE3 : ℝ) * r ^ 3| ≤ 556 / 10000 * (1 / 512) ^ 3 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c3 hr3 (by positivity) (by norm_num)
  have p4 : |(qE4 : ℝ) * r ^ 4| ≤ 97 / 10000 * (1 / 512) ^ 4 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c4 hr4 (by positivity) (by norm_num)
  have p5 : |(qE5 : ℝ) * r ^ 5| ≤ 14 / 10000 * (1 / 512) ^ 5 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c5 hr5 (by positivity) (by norm_num)
  have p1 : |(qE1 : ℝ) * r| ≤ 6932 / 10000 * (1 / 512) := pm c1 hr
  -- `Z = 2^(r + tl)`: `S = Z - 1 - Pr - tl·(E1 + 2·E2·r)`
  have hT := pzTaylor hr
  have hTl := pzTl hr htl'
  set Pr : ℝ := qE1 * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 with hPr
  set Z := (2 : ℝ) ^ (r + tl) with hZd
  have hZ : Z = (2 : ℝ) ^ r * (2 : ℝ) ^ tl := Mathri.Real.two_rpow_add r tl
  set S := Z - 1 - Pr - tl * ((qE1 : ℝ) + 2 * qE2 * r) with hSd
  have hS : |S| ≤ 103 / 100 / 2 ^ 64 + 7 / 10 / 2 ^ 20 * |tl| := by
    have e : S = -(Pr - ((2 : ℝ) ^ r - 1)) +
        ((2 : ℝ) ^ r * ((2 : ℝ) ^ tl - 1) - tl * ((qE1 : ℝ) + 2 * qE2 * r)) := by
      rw [hSd, hZ]; ring
    rw [e]
    have := abs_add_le (-(Pr - ((2 : ℝ) ^ r - 1)))
      ((2 : ℝ) ^ r * ((2 : ℝ) ^ tl - 1) - tl * ((qE1 : ℝ) + 2 * qE2 * r))
    rw [abs_neg] at this
    linarith only [this, hT, hTl]
  have hPrb : |Pr| ≤ 13550 / 10000000 := by
    have s1 := abs_add_le (qE1 * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 : ℝ) (qE5 * r ^ 5)
    have s2 := abs_add_le (qE1 * r + qE2 * r ^ 2 + qE3 * r ^ 3 : ℝ) (qE4 * r ^ 4)
    have s3 := abs_add_le (qE1 * r + qE2 * r ^ 2 : ℝ) (qE3 * r ^ 3)
    have s4 := abs_add_le (qE1 * r : ℝ) (qE2 * r ^ 2)
    rw [hPr]
    linarith only [s1, s2, s3, s4, p1, p2, p3, p4, p5]
  have hm0 : |(qE1 : ℝ) + 2 * qE2 * r| ≤ 6942 / 10000 := by
    have := abs_add_le (qE1 : ℝ) (2 * qE2 * r)
    have h2 : |2 * (qE2 : ℝ) * r| ≤ 2 * (2403 / 10000) * (1 / 512) := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left c2 (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul this hr hra (by norm_num)
    linarith only [this, h2, c1]
  have hTl0 : |tl * ((qE1 : ℝ) + 2 * qE2 * r)| ≤ |tl| * (6942 / 10000) := pm le_rfl hm0
  have hZ1 : |Z - 1| ≤ 136 / 100000 := by
    have e : Z - 1 = S + Pr + tl * ((qE1 : ℝ) + 2 * qE2 * r) := by rw [hSd]; ring
    rw [e]
    have := abs_add_le (S + Pr) (tl * ((qE1 : ℝ) + 2 * qE2 * r))
    have := abs_add_le S Pr
    linarith only [this, ‹|S + Pr + tl * ((qE1 : ℝ) + 2 * qE2 * r)| ≤ _›, hS, hPrb, hTl0, htl']
  have hZa : |Z| ≤ 100136 / 100000 := by
    have := abs_add_le (Z - 1) 1; rw [sub_add_cancel, abs_one] at this; linarith only [this, hZ1]
  -- `2^-δ`
  have hδs : |-δ| ≤ 1 / 2 ^ 40 := by
    rw [abs_neg]
    have := mul_le_mul_of_nonneg_left hΘ (by norm_num : (0 : ℝ) ≤ 111 / 100 / 2 ^ 65)
    linarith only [hδ, this]
  have hB2 := two_rpow_small hδs
  set Bd := (2 : ℝ) ^ (-δ) with hBdd
  have hδL : |-δ * Real.log 2| ≤ 6932 / 10000 * |δ| := by
    rw [abs_mul, abs_neg, abs_of_pos (show (0 : ℝ) < Real.log 2 by linarith only [hκ1])]
    have := mul_le_mul_of_nonneg_left hκ2.le hδa; linarith only [this]
  have hδL2 : (-δ * Real.log 2) ^ 2 ≤ 1 / 2 ^ 100 := by
    have h1 : |-δ * Real.log 2| ≤ 1 / 2 ^ 50 := by
      have := mul_le_mul_of_nonneg_left hΘ (by norm_num : (0 : ℝ) ≤ 111 / 100 / 2 ^ 65)
      linarith only [hδL, hδ, this]
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith only [this]
  have hB1 : |Bd - 1| ≤ 6932 / 10000 * |δ| + 1 / 2 ^ 100 := by
    have := abs_add_le (Bd - (1 + -δ * Real.log 2)) (-δ * Real.log 2)
    rw [show Bd - (1 + -δ * Real.log 2) + -δ * Real.log 2 = Bd - 1 by ring] at this
    linarith only [this, hB2, hδL, hδL2]
  have hBa : |Bd| ≤ 1 + 1 / 2 ^ 50 := by
    have := abs_add_le (Bd - 1) 1; rw [sub_add_cancel, abs_one] at this
    have := mul_le_mul_of_nonneg_left hΘ (by norm_num : (0 : ℝ) ≤ 111 / 100 / 2 ^ 65)
    linarith only [‹|Bd| ≤ |Bd - 1| + 1›, hB1, hδ, this]
  -- the table's `g`
  have h1tr : |1 + tr| ≤ 1 + 1 / 2 ^ 53 := by
    have := abs_add_le 1 tr; rw [abs_one] at this; linarith only [this, htr]
  have hg' : |g - (1 + tr)| ≤ (1 + 1 / 2 ^ 53) / 2 ^ 64 := by
    have : (1 + tr) / 2 ^ 64 ≤ (1 + 1 / 2 ^ 53) / 2 ^ 64 := by
      have := (abs_le.1 htr).2; linarith only [this]
    linarith only [hg, this]
  have T7 : |(g - (1 + tr)) * Z * Bd| ≤ (1 + 1 / 2 ^ 53) / 2 ^ 64 * (100136 / 100000) *
      (1 + 1 / 2 ^ 50) := pm (pm hg' hZa) hBa
  have T8 : |(1 + tr) * Z * (Bd - 1)| ≤ (1 + 1 / 2 ^ 53) * (100136 / 100000) *
      (6932 / 10000 * |δ| + 1 / 2 ^ 100) := pm (pm h1tr hZa) hB1
  -- `tr·(Z - 1 - r·(E1 + 2·E2·r))`
  have hZr : |Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r)| ≤ 1 / 2 ^ 20 + 6943 / 10000 * |tl| := by
    have e : Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r) = S + (-(qE2 * r ^ 2) + qE3 * r ^ 3 + qE4 * r ^ 4 +
        qE5 * r ^ 5) + tl * ((qE1 : ℝ) + 2 * qE2 * r) := by rw [hSd, hPr]; ring
    rw [e]
    have s1 := abs_add_le (S + (-(qE2 * r ^ 2) + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5) : ℝ)
      (tl * ((qE1 : ℝ) + 2 * qE2 * r))
    have s2 := abs_add_le S (-(qE2 * r ^ 2) + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 : ℝ)
    have s3 := abs_add_le (-(qE2 * r ^ 2) + qE3 * r ^ 3 + qE4 * r ^ 4 : ℝ) (qE5 * r ^ 5)
    have s4 := abs_add_le (-(qE2 * r ^ 2) + qE3 * r ^ 3 : ℝ) (qE4 * r ^ 4)
    have s5 := abs_add_le (-(qE2 * r ^ 2) : ℝ) (qE3 * r ^ 3)
    rw [abs_neg] at s5
    linarith only [s1, s2, s3, s4, s5, hS, p2, p3, p4, p5, hTl0, htl', htla]
  have T3 : |tr * (Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r))| ≤
      1 / 2 ^ 53 * (1 / 2 ^ 20 + 6943 / 10000 * |tl|) := pm htr hZr
  have e : g * Z * Bd - 1 - (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2)) + r * qE1 + ((tr * r + tl) * (r * (2 * qE2) + qE1) + tr)) =
      S + tr * (Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r)) + (g - (1 + tr)) * Z * Bd +
        (1 + tr) * Z * (Bd - 1) := by
    rw [hSd, hPr]; ring
  rw [e]
  have k1 := abs_add_le (S + tr * (Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r)) + (g - (1 + tr)) * Z * Bd)
    ((1 + tr) * Z * (Bd - 1))
  have k2 := abs_add_le (S + tr * (Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r))) ((g - (1 + tr)) * Z * Bd)
  have k3 := abs_add_le S (tr * (Z - 1 - r * ((qE1 : ℝ) + 2 * qE2 * r)))
  linarith only [k1, k2, k3, hS, T3, T7, T8, htl, hδ, hΘ0, htla, hδa]

set_option maxHeartbeats 4000000 in
/-- The roundings of the center: `r²·P + r·E1 + c` against `C0`. -/
private theorem pzRnd {r tl tr Θ r2 A B P m tl2 c : ℝ}
    (hr : |r| ≤ 1 / 512) (htr : |tr| ≤ 1 / 2 ^ 53)
    (htl : |tl| ≤ 104 / 100 / 2 ^ 47 * Θ + 1 / 2 ^ 150) (hΘ0 : 0 ≤ Θ)
    (er2 : |r2 - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (eA : |A - (r * qE5 + qE4)| ≤ 1 / 9007199254740992 * |r * qE5 + qE4| + 1 / 2 ^ 200)
    (eB : |B - (r * qE3 + qE2)| ≤ 1 / 9007199254740992 * |r * qE3 + qE2| + 1 / 2 ^ 200)
    (eP : |P - (r2 * A + B)| ≤ 1 / 9007199254740992 * |r2 * A + B| + 1 / 2 ^ 200)
    (em : |m - (r * (2 * qE2) + qE1)| ≤ 1 / 9007199254740992 * |r * (2 * qE2) + qE1| + 1 / 2 ^ 200)
    (etl2 : |tl2 - (tr * r + tl)| ≤ 1 / 9007199254740992 * |tr * r + tl| + 1 / 2 ^ 200)
    (ec : |c - (tl2 * m + tr)| ≤ 1 / 9007199254740992 * |tl2 * m + tr| + 1 / 2 ^ 200) :
    |r2 * P + r * qE1 + c - (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2)) + r * qE1 + ((tr * r + tl) * (r * (2 * qE2) + qE1) + tr))| ≤ 1 / 100 / 2 ^ 62 + 8 / 100 / 2 ^ 65 * Θ := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := pzCoef
  have hra := abs_nonneg r
  have htla := abs_nonneg tl
  have hr2 : |r| ^ 2 ≤ (1 / 512) ^ 2 := pow_le_pow_left₀ hra hr 2
  have hrr : |r * r| ≤ (1 / 512) ^ 2 := by rw [← sq, abs_pow]; exact hr2
  have hm0 : |(qE1 : ℝ) + 2 * qE2 * r| ≤ 6942 / 10000 := by
    have := abs_add_le (qE1 : ℝ) (2 * qE2 * r)
    have h2 : |2 * (qE2 : ℝ) * r| ≤ 2 * (2403 / 10000) * (1 / 512) := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left c2 (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul this hr hra (by norm_num)
    linarith only [this, h2, c1]
  have hA0 : |r * (qE5 : ℝ) + qE4| ≤ 98 / 10000 := by
    have := abs_add_le (r * (qE5 : ℝ)) qE4
    have := pm hr c5
    linarith only [this, ‹|r * (qE5 : ℝ) + qE4| ≤ _›, c4]
  have hAb : |A| ≤ 99 / 10000 := by
    have := abs_le_of_sub eA; linarith only [this, hA0]
  have hB0 : |r * (qE3 : ℝ) + qE2| ≤ 2405 / 10000 := by
    have := abs_add_le (r * (qE3 : ℝ)) qE2
    have := pm hr c3
    linarith only [this, ‹|r * (qE3 : ℝ) + qE2| ≤ _›, c2]
  have hBb : |B| ≤ 2406 / 10000 := by
    have := abs_le_of_sub eB; linarith only [this, hB0]
  have hr2b : |r2| ≤ 1 / 2 ^ 17 := by
    have := abs_le_of_sub er2; linarith only [this, hrr]
  have hP0 : |r2 * A + B| ≤ 2407 / 10000 := by
    have := abs_add_le (r2 * A) B
    have := pm hr2b hAb
    linarith only [this, ‹|r2 * A + B| ≤ _›, hBb]
  have hPb : |P| ≤ 2408 / 10000 := by
    have := abs_le_of_sub eP; linarith only [this, hP0]
  have T1 : |(r * r - r2) * P| ≤ (1 / 9007199254740992 * (1 / 512) ^ 2 + 1 / 2 ^ 200) * (2408 / 10000) := by
    refine pm ?_ hPb
    rw [abs_sub_comm]; linarith only [er2, hrr]
  have hQ4P : |r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B))| ≤
      1 / 2 ^ 53 := by
    have e : r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B)) =
        -((r2 - r * r) * A + r * r * (A - (r * qE5 + qE4)) + (B - (r * qE3 + qE2))) -
          (P - (r2 * A + B)) := by ring
    rw [e]
    have a1 := pm (show |r2 - r * r| ≤ 1 / 9007199254740992 * (1 / 512) ^ 2 + 1 / 2 ^ 200 by
      linarith only [er2, hrr]) hAb
    have a2 := pm hrr (show |A - (r * qE5 + qE4)| ≤ 1 / 9007199254740992 * (98 / 10000) + 1 / 2 ^ 200 by
      linarith only [eA, hA0])
    have s1 := abs_sub (-((r2 - r * r) * A + r * r * (A - (r * qE5 + qE4)) + (B - (r * qE3 + qE2))))
      (P - (r2 * A + B))
    rw [abs_neg] at s1
    have s2 := abs_add_le ((r2 - r * r) * A + r * r * (A - (r * qE5 + qE4))) (B - (r * qE3 + qE2))
    have s3 := abs_add_le ((r2 - r * r) * A) (r * r * (A - (r * qE5 + qE4)))
    linarith only [s1, s2, s3, a1, a2, eB, hB0, eP, hP0]
  have T2 : |r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B)))| ≤
      (1 / 512) ^ 2 * (1 / 2 ^ 53) := pm hrr hQ4P
  -- the `c` side
  have htrr : |tr * r + tl| ≤ 1 / 2 ^ 62 + |tl| := by
    have := abs_add_le (tr * r) tl
    have := pm htr hr
    linarith only [this, ‹|tr * r + tl| ≤ _›]
  have hm1 : |r * (2 * (qE2 : ℝ)) + qE1| ≤ 6942 / 10000 := by
    rw [show r * (2 * (qE2 : ℝ)) + qE1 = qE1 + 2 * qE2 * r by ring]; exact hm0
  have hmb : |m| ≤ 6943 / 10000 := by
    have := abs_le_of_sub em; linarith only [this, hm1]
  have htl2 : |tl2| ≤ 1 / 2 ^ 61 + 10001 / 10000 * |tl| := by
    have := abs_le_of_sub etl2; linarith only [this, htrr, htla]
  have hc0 : |tl2 * m + tr| ≤ 1 / 2 ^ 52 + 6944 / 10000 * |tl| := by
    have := abs_add_le (tl2 * m) tr
    have := pm htl2 hmb
    linarith only [this, ‹|tl2 * m + tr| ≤ _›, htr, htla]
  have T4 : |c - (tl2 * m + tr)| ≤ 1 / 9007199254740992 * (1 / 2 ^ 52 + 6944 / 10000 * |tl|) +
      1 / 2 ^ 200 := by linarith only [ec, hc0]
  have T5 : |(tl2 - (tr * r + tl)) * m| ≤
      (1 / 9007199254740992 * (1 / 2 ^ 62 + |tl|) + 1 / 2 ^ 200) * (6943 / 10000) := by
    refine pm ?_ hmb; linarith only [etl2, htrr]
  have T6 : |(tr * r + tl) * (m - (r * (2 * qE2) + qE1))| ≤
      (1 / 2 ^ 62 + |tl|) * (1 / 9007199254740992 * (6942 / 10000) + 1 / 2 ^ 200) := by
    refine pm htrr ?_; linarith only [em, hm1]
  have e : r2 * P + r * qE1 + c - (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2)) + r * qE1 + ((tr * r + tl) * (r * (2 * qE2) + qE1) + tr)) =
      -((r * r - r2) * P +
        r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B))) -
        (c - (tl2 * m + tr)) - (tl2 - (tr * r + tl)) * m - (tr * r + tl) * (m - (r * (2 * qE2) + qE1))) := by
    ring
  rw [e, abs_neg]
  have k3 := abs_sub ((r * r - r2) * P +
        r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B))) -
        (c - (tl2 * m + tr)) - (tl2 - (tr * r + tl)) * m) ((tr * r + tl) * (m - (r * (2 * qE2) + qE1)))
  have k4 := abs_sub ((r * r - r2) * P +
        r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B))) -
        (c - (tl2 * m + tr))) ((tl2 - (tr * r + tl)) * m)
  have k5 := abs_sub ((r * r - r2) * P +
        r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B))))
      (c - (tl2 * m + tr))
  have k6 := abs_add_le ((r * r - r2) * P)
      (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2) - (r2 * A + B) - (P - (r2 * A + B))))
  linarith only [k3, k4, k5, k6, T1, T2, T4, T5, T6, htl, hΘ0, htla]

/-- **The center**: `g·2^(r + tl)·2^-δ - 1` against `r²·P + r·E1 + c`. -/
theorem pzCenter {r tl tr g δ Θ r2 A B P m tl2 c : ℝ}
    (hr : |r| ≤ 1 / 512) (htr : |tr| ≤ 1 / 2 ^ 53)
    (htl : |tl| ≤ 104 / 100 / 2 ^ 47 * Θ + 1 / 2 ^ 150) (htl' : |tl| ≤ 1 / 2 ^ 36)
    (hδ : |δ| ≤ 111 / 100 / 2 ^ 65 * Θ + 1 / 2 ^ 150) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ 1014)
    (hg : |g - (1 + tr)| ≤ (1 + tr) / 2 ^ 64)
    (er2 : |r2 - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (eA : |A - (r * qE5 + qE4)| ≤ 1 / 9007199254740992 * |r * qE5 + qE4| + 1 / 2 ^ 200)
    (eB : |B - (r * qE3 + qE2)| ≤ 1 / 9007199254740992 * |r * qE3 + qE2| + 1 / 2 ^ 200)
    (eP : |P - (r2 * A + B)| ≤ 1 / 9007199254740992 * |r2 * A + B| + 1 / 2 ^ 200)
    (em : |m - (r * (2 * qE2) + qE1)| ≤ 1 / 9007199254740992 * |r * (2 * qE2) + qE1| + 1 / 2 ^ 200)
    (etl2 : |tl2 - (tr * r + tl)| ≤ 1 / 9007199254740992 * |tr * r + tl| + 1 / 2 ^ 200)
    (ec : |c - (tl2 * m + tr)| ≤ 1 / 9007199254740992 * |tl2 * m + tr| + 1 / 2 ^ 200) :
    |g * (2 : ℝ) ^ (r + tl) * (2 : ℝ) ^ (-δ) - 1 - (r2 * P + r * qE1 + c)| ≤
      52 / 100 / 2 ^ 62 + 104 / 100 / 2 ^ 65 * Θ := by
  have h1 := pzAnal hr htr htl htl' hδ hΘ0 hΘ hg
  have h2 := pzRnd (Θ := Θ) hr htr htl hΘ0 er2 eA eB eP em etl2 ec
  have := abs_sub_le (g * (2 : ℝ) ^ (r + tl) * (2 : ℝ) ^ (-δ) - 1) (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2)) + r * qE1 + ((tr * r + tl) * (r * (2 * qE2) + qE1) + tr)) (r2 * P + r * qE1 + c)
  rw [abs_sub_comm (r * r * (r * r * (r * qE5 + qE4) + (r * qE3 + qE2)) + r * qE1 + ((tr * r + tl) * (r * (2 * qE2) + qE1) + tr)) (r2 * P + r * qE1 + c)] at this
  linarith only [this, h1, h2]

/-- **Ziv's test on real numbers**: the two `q`s straddle `Λ`. -/
theorem pzZivReal {Λ r2P rq c Ev Θ cl ch wl wh ql qh : ℝ}
    (hc : |Λ - (r2P + rq + c)| ≤ 52 / 100 / 2 ^ 62 + 104 / 100 / 2 ^ 65 * Θ)
    (hE : 1624 / 1000 / 2 ^ 62 + 1124 / 1000 / 2 ^ 65 * Θ ≤ Ev) (hE2 : Ev ≤ 1 / 2 ^ 50)
    (hcb : |c| ≤ 1 / 2 ^ 36) (hΘ0 : 0 ≤ Θ)
    (ecl : |cl - (c - Ev)| ≤ 1 / 9007199254740992 * |c - Ev| + 1 / 2 ^ 200)
    (ech : |ch - (c + Ev)| ≤ 1 / 9007199254740992 * |c + Ev| + 1 / 2 ^ 200)
    (ewl : |wl - (rq + cl)| ≤ 1 / 2 ^ 63) (ewh : |wh - (rq + ch)| ≤ 1 / 2 ^ 63)
    (eql : |ql - (r2P + wl)| ≤ 1 / 2 ^ 63) (eqh : |qh - (r2P + wh)| ≤ 1 / 2 ^ 63) :
    ql ≤ Λ ∧ Λ ≤ qh := by
  have hE0 : 0 ≤ Ev := le_trans (by positivity) hE
  have a1 : |c - Ev| ≤ 1 / 2 ^ 35 := by
    have := abs_sub c Ev; rw [abs_of_nonneg hE0] at this; linarith only [this, hcb, hE2]
  have a2 : |c + Ev| ≤ 1 / 2 ^ 35 := by
    have := abs_add_le c Ev; rw [abs_of_nonneg hE0] at this; linarith only [this, hcb, hE2]
  obtain ⟨l1, l2⟩ := abs_le.1 hc
  obtain ⟨-, m1⟩ := abs_le.1 ecl
  obtain ⟨m2, -⟩ := abs_le.1 ech
  obtain ⟨-, w1⟩ := abs_le.1 ewl
  obtain ⟨w2, -⟩ := abs_le.1 ewh
  obtain ⟨-, q1⟩ := abs_le.1 eql
  obtain ⟨q2, -⟩ := abs_le.1 eqh
  constructor <;> linarith

end Mathri.Pow.F64.LnCR
