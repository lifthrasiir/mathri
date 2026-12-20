/-
The reflection's quotient in binary64 (`Mathri.Tgamma.tgQ`): for `-184 < x ≤ -8.5` not an integer,
with `n = round(x)`, `t = x - n`, `q1 + q2` within `2^-56 + 2^-82` of
`Q = Γ(1 + t)·Γ(1 - t)/(|t|·(-x))`, relative, and `|q2| ≤ 2^-47·q1` (`tgQ_spec`).
-/
module

public import Mathri.Tgamma.F64.NegFn
import Mathri.Tgamma.F64.NegProd
import Mathri.Tgamma.F64.MidRed
import Mathri.Tgamma.F64.Div
import Mathri.Tgamma.F64.DD
import Mathri.Pow.F64.Core

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP lt_dec)

set_option exponentiation.threshold 2000

/-- `q2` is small: `q1 + q2` is near `(ph + pl)/(dh + dl)`, and that near `ph/dh`. -/
private theorem q2_small {ph pl dh dl q1 q2 : ℝ} (hdh : 0 < dh) (hph : 0 < ph)
    (hpl : |pl| ≤ 1 / 2 ^ 49 * ph) (hdl : |dl| ≤ 1 / 2 ^ 52 * dh)
    (hq1 : |q1 - ph / dh| ≤ 1 / 2 ^ 53 * (ph / dh) + 1 / 2 ^ 1000)
    (hq : |q1 + q2 - (ph + pl) / (dh + dl)| ≤ 1 / 2 ^ 84 * |(ph + pl) / (dh + dl)|)
    (hA : 1 / 2 ^ 20 ≤ ph / dh) :
    |q2| ≤ 1 / 2 ^ 47 * q1 ∧ (1 - 1 / 2 ^ 52) * (ph / dh) ≤ q1 ∧ q1 ≤ (1 + 1 / 2 ^ 52) * (ph / dh) := by
  set A := ph / dh with hAd
  set u := pl / ph with hud
  set v := dl / dh with hvd
  have hu : |u| ≤ 1 / 2 ^ 49 := by
    rw [hud, abs_div, abs_of_pos hph, div_le_iff₀ hph]; linarith only [hpl]
  have hv : |v| ≤ 1 / 2 ^ 52 := by
    rw [hvd, abs_div, abs_of_pos hdh, div_le_iff₀ hdh]; linarith only [hdl]
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  have hv1 : 0 < 1 + v := by linarith only [hv'.1]
  have hdd : 0 < dh + dl := by
    have := abs_le.1 hdl; linarith only [this.1, hdh]
  have eB : (ph + pl) / (dh + dl) = A + A * ((u - v) / (1 + v)) := by
    have e1 : 1 + v = (dh + dl) / dh := by rw [hvd]; field_simp
    have e2 : u - v = (pl * dh - ph * dl) / (ph * dh) := by rw [hud, hvd]; field_simp
    rw [e1, e2, hAd]
    field_simp
    ring
  have hw : |(u - v) / (1 + v)| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hv1, div_le_iff₀ hv1, abs_le]
    constructor <;> nlinarith only [hu'.1, hu'.2, hv'.1, hv'.2]
  have hA0 : 0 < A := by linarith only [hA]
  have hBA : |(ph + pl) / (dh + dl) - A| ≤ 1 / 2 ^ 48 * A := by
    rw [eB, add_sub_cancel_left, abs_mul, abs_of_pos hA0, mul_comm]
    exact mul_le_mul_of_nonneg_right hw hA0.le
  have hB : |(ph + pl) / (dh + dl)| ≤ 2 * A := by
    have := abs_le_of_sub hBA; rw [abs_of_pos hA0] at this; linarith only [this, hA0]
  have hq1' := abs_le.1 hq1
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * A := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 20) := by norm_num
    nlinarith only [this, hA]
  refine ⟨?_, by linarith only [hq1'.1, hη], by linarith only [hq1'.2, hη]⟩
  have e : q2 = (q1 + q2 - (ph + pl) / (dh + dl)) + ((ph + pl) / (dh + dl) - A) - (q1 - A) := by ring
  rw [e]
  have h1 := abs_add_le (q1 + q2 - (ph + pl) / (dh + dl)) ((ph + pl) / (dh + dl) - A)
  have h2 := abs_sub (q1 + q2 - (ph + pl) / (dh + dl) + ((ph + pl) / (dh + dl) - A)) (q1 - A)
  have h3 := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 1 / 2 ^ 84 by norm_num)
  linarith only [h1, h2, h3, hq, hBA, hq1'.1, hq1, hη]

/-- `|t|`: exact. -/
theorem tgAbs_spec {t : Binary64} (ft : Fin64 t) : Fin64 (tgAbs t) ∧ val (tgAbs t) = |val t| := by
  obtain ⟨f0, v0⟩ := of_decodes (w := wZero64) (q := 0) (by decide +kernel)
  push_cast at v0
  unfold tgAbs
  by_cases h : val t < 0
  · rw [ite_eq_left ((lt_dec ft f0).2 (by rw [v0]; exact h))]
    exact ⟨neg_fin ft, by rw [val_neg ft, abs_of_neg h]⟩
  · rw [ite_eq_right (fun c => h (by have := (lt_dec ft f0).1 c; rwa [v0] at this))]
    push Not at h
    exact ⟨ft, (abs_of_nonneg h).symm⟩

/-- **The quotient** `Q = Γ(1 + t)·Γ(1 - t)/(|t|·y)`, `y = -x`, as `q1 + q2`. -/
theorem tgQ_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (h1 : 17 / 2 ≤ -val x)
    (h2 : -val x < 184) (hni : ∀ j : ℤ, val x ≠ j) :
    ∃ n : ℤ, Fin64 (tgR x) ∧ val (tgR x) = n ∧ Fin64 (tgTt x) ∧ val (tgTt x) = val x - n ∧
      val x - n ≠ 0 ∧ |val x - n| ≤ 1 / 2 ∧
      Fin64 (tgQ nf x).1 ∧ Fin64 (tgQ nf x).2 ∧
      |val (tgQ nf x).1 + val (tgQ nf x).2 -
          Real.Gamma (1 + (val x - n)) * Real.Gamma (1 - (val x - n)) / (|val x - n| * -val x)| ≤
        (1 / 2 ^ 56 + 1 / 2 ^ 82) *
          (Real.Gamma (1 + (val x - n)) * Real.Gamma (1 - (val x - n)) / (|val x - n| * -val x)) ∧
      |val (tgQ nf x).2| ≤ 1 / 2 ^ 47 * val (tgQ nf x).1 ∧
      1 / 2 ^ 12 ≤ val (tgQ nf x).1 ∧ val (tgQ nf x).1 ≤ 2 ^ 53 := by
  have hη := η_le
  have hax : |val x| = -val x := abs_of_neg (by linarith only [h1])
  obtain ⟨n, hn, fr, vr, ft, vt, -⟩ := tgRed_spec fx (by rw [hax]; linarith only [h1])
    (by rw [hax]; linarith only [h2])
  refine ⟨n, fr, vr, ft, vt, ?_⟩
  -- `x` on the grid of `2^-49`: `t ≠ 0` is at least `2^-49`, on the grid of `2^-108`
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) 3 (by rw [hax]; norm_num; linarith only [h1])
  have ht0 : val x - n ≠ 0 := fun h => hni n (by linarith only [h])
  have htN : val x - n = ((N - n * 2 ^ 49 : ℤ) : ℝ) * 2 ^ (-49 : ℤ) := by
    rw [hN]; push_cast
    have : (2 : ℝ) ^ 49 * 2 ^ (-49 : ℤ) = 1 := by norm_num
    linear_combination (-(n : ℝ)) * this
  have ht49 : 1 / 2 ^ 49 ≤ |val x - n| := by
    rw [htN, abs_mul, abs_of_pos (two_zpow_pos _)]
    have hz : N - n * 2 ^ 49 ≠ 0 := fun h => ht0 (by rw [htN, h]; simp)
    have : (1 : ℝ) ≤ |((N - n * 2 ^ 49 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    have e : (2 : ℝ) ^ (-49 : ℤ) = 1 / 2 ^ 49 := by norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 49)
    linarith only [this]
  refine ⟨ht0, hn, ?_⟩
  -- the numerator
  obtain ⟨fp1, fp2, ep, bp2, bp1, bp1'⟩ := tgP_spec nf ft (by rw [vt]; exact hn)
    (N := (N - n * 2 ^ 49) * 2 ^ 59) (by
      rw [vt, htN]; push_cast
      have : (2 : ℝ) ^ (-49 : ℤ) = 2 ^ 59 * 2 ^ (-108 : ℤ) := by norm_num
      rw [this]; ring)
  rw [vt] at ep
  set G := Real.Gamma (1 + (val x - n)) * Real.Gamma (1 - (val x - n)) with hGd
  set P := tgP nf (tgTt x) with hPd
  have hG0 : 0 < G := by
    have := abs_le.1 hn
    exact mul_pos (Real.Gamma_pos_of_pos (by linarith only [this.1]))
      (Real.Gamma_pos_of_pos (by linarith only [this.2]))
  have ep' := abs_le.1 ep
  have hp1 : 0 < val P.1 := by
    by_contra hc; push Not at hc
    rw [abs_of_nonpos hc] at bp2
    have := abs_le.1 bp2
    have h4 : (0 : ℝ) < (1 - (1 / 2 ^ 56 + 1 / 2 ^ 90)) * G := mul_pos (by norm_num) hG0
    linarith only [ep'.1, this.2, hc, h4]
  rw [abs_of_pos hp1] at bp2 bp1 bp1'
  -- the denominator
  obtain ⟨fa, va⟩ := tgAbs_spec ft
  rw [vt] at va
  have fy := neg_fin fx
  have vy := val_neg fx
  obtain ⟨fdh, fdl, vdl⟩ := tg_tp nf fa fy (by rw [va, abs_abs]; linarith only [ht49])
    (by rw [va, abs_abs]; linarith only [hn]) (by rw [vy, abs_of_pos (by linarith only [h1])]; linarith only [h1])
    (by rw [vy, abs_of_pos (by linarith only [h1])]; linarith only [h2])
  set dh := tgAbs (tgTt x) * -x with hdhd
  set dl := pdTP nf (tgAbs (tgTt x)) (-x) dh with hdld
  rw [va, vy] at vdl
  set D := |val x - n| * -val x with hDd
  have hD1 : 17 / 2 ^ 50 ≤ D := by
    rw [hDd]; nlinarith only [ht49, h1]
  have hD2 : D ≤ 92 := by
    rw [hDd]; nlinarith only [hn, h1, h2, abs_nonneg (val x - n)]
  have hdhe := rerr D
  rw [hDd, ← va, ← vy, ← mul_val fdh, va, vy, ← hDd, abs_of_pos (a := D) (by linarith only [hD1])] at hdhe
  have hdhe' := abs_le.1 hdhe
  have hdh1 : 16 / 2 ^ 50 ≤ val dh := by linarith only [hdhe'.1, hD1]
  have hdh2 : val dh ≤ 93 := by linarith only [hdhe'.2, hD2]
  have hdl : |val dl| ≤ 1 / 2 ^ 52 * val dh := by
    rw [vdl, abs_sub_comm]; linarith only [hdhe, hD1, hdhe'.1]
  have hsum : val dh + val dl = D := by rw [vdl]; ring
  -- the quotient
  have hA1 : 1 / 2 ^ 11 ≤ val P.1 / val dh := by
    rw [le_div_iff₀ (by linarith only [hdh1])]; linarith only [bp1, hdh2]
  have hA2 : val P.1 / val dh ≤ 2 ^ 52 := by
    rw [div_le_iff₀ (by linarith only [hdh1])]; linarith only [bp1', hdh1]
  have hdh0 : 0 < val dh := by linarith only [hdh1]
  obtain ⟨fq1, fq2, eq⟩ := tg_div nf fp1 fp2 fdh fdl
    (by rw [abs_of_pos hp1]; linarith only [bp1]) (by rw [abs_of_pos hp1]; linarith only [bp1'])
    (by rw [abs_of_pos hdh0]; linarith only [hdh1]) (by rw [abs_of_pos hdh0]; linarith only [hdh2])
    (by rw [abs_of_pos (by positivity)]; linarith only [hA1])
    (by rw [abs_of_pos (by positivity)]; linarith only [hA2])
    (by rw [abs_of_pos hp1]; linarith only [bp2, hp1])
    (by rw [abs_of_pos hdh0]; linarith only [hdl, hdh0])
  unfold tgQ
  dsimp only
  rw [← hPd]
  have hq1 : (ddDiv nf P.1 P.2 dh dl).1 = P.1 / dh := rfl
  have fdiv : Fin64 (P.1 / dh) := by rw [← hq1]; exact fq1
  have hq1e := rerr (val P.1 / val dh)
  rw [← div_val fdh fdiv, ← hq1, abs_of_pos (a := val P.1 / val dh) (div_pos hp1 hdh0)] at hq1e
  obtain ⟨q2s, q1lo, q1hi⟩ := q2_small hdh0 hp1 bp2 hdl hq1e eq (le_trans (by norm_num) hA1)
  refine ⟨fq1, fq2, ?_, q2s, ?_, ?_⟩
  · rw [hsum] at eq
    have hQ0 : 0 < G / D := div_pos hG0 (by linarith only [hD1])
    -- (P1 + P2)/D within (2^-56 + 2^-90)·G/D of G/D
    have hPD : |(val P.1 + val P.2) / D - G / D| ≤ (1 / 2 ^ 56 + 1 / 2 ^ 90) * (G / D) := by
      rw [← sub_div, abs_div, abs_of_pos (a := D) (by linarith only [hD1]), mul_div_assoc']
      exact div_le_div_of_nonneg_right ep (by linarith only [hD1])
    have hPD' := abs_le_of_sub hPD
    rw [abs_of_pos hQ0] at hPD'
    have h3 := mul_le_mul_of_nonneg_left hPD' (show (0 : ℝ) ≤ 1 / 2 ^ 84 by norm_num)
    have h4 := abs_add_le (val (ddDiv nf P.1 P.2 dh dl).1 + val (ddDiv nf P.1 P.2 dh dl).2 -
      (val P.1 + val P.2) / D) ((val P.1 + val P.2) / D - G / D)
    rw [show val (ddDiv nf P.1 P.2 dh dl).1 + val (ddDiv nf P.1 P.2 dh dl).2 -
      (val P.1 + val P.2) / D + ((val P.1 + val P.2) / D - G / D) =
      val (ddDiv nf P.1 P.2 dh dl).1 + val (ddDiv nf P.1 P.2 dh dl).2 - G / D by ring] at h4
    have h5 : G / D * (1 / 2 ^ 84 * (1 / 2 ^ 56 + 1 / 2 ^ 90)) ≤ G / D * (1 / 2 ^ 83) :=
      mul_le_mul_of_nonneg_left (by norm_num) hQ0.le
    nlinarith only [h3, h4, eq, hPD, h5, hQ0]
  · linarith only [q1lo, hA1]
  · linarith only [q1hi, hA2]

end Mathri.Tgamma
