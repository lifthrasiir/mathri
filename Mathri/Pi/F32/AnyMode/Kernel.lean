/-
The binary64 kernel of `sinf_cr` (`Mathri.Sin.crKF`) in a rounding mode `m` (`Mathri.Pi.pfKFM`),
on the exact reduced argument `t = 128·A - K` of the π functions (`|t| ≤ 1/2`, no reduction error).
Faithful results need far less than the correctly rounded `sinf`, so the bound is coarse:

* every operation errs by at most `2u·|z| + 2η` (`Mathri.F64.roundAtM_err`), and the kernel's
  rounding error is within `2^-49·(|sn| + |cs·t|) + 2^-190` (`pfKM_real`, `pfKFM_round`);
* the table and the polynomials (`Mathri.Sin.crK_sin` with no rounding, `crTab_spec`) leave
  `(u + G)·|sin(πA)| + 2^-190`;
* `|sin a| + |θ| ≤ 256·|sin(a + θ)|` for `a = jπ/128`, `|θ| ≤ π/256` (`sin_sum_le`),

so the kernel is within `2^-39·|sin(πA)| + 2^-189` of `sin(πA)` (`Mathri.Pi.pfKerGM_spec` in
`Mathri.Pi.F32.P0.KerSpec`, for this kernel and the one with FMA).
-/
module

import Mathri.Pi.F32.AnyMode.Fn
public import Mathri.Pi.F32.Red
public import Mathri.Sin.F32.CR.Core
import Mathri.Tan.F32.Core

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The rounding error, on real numbers -/

/-- An operation error in any mode with numerals. -/
theorem weakenM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
  have := η_le; rw [u_eq] at h; linarith

set_option maxHeartbeats 1000000 in
/-- The kernel's rounding error in any mode, coarsely: each hypothesis is one operation. -/
theorem pfKM_real {T SN CS d0 d1 s0 s1 t2 cst m1 c m2 s a1 a2 tc b1 b2 ts r : ℝ}
    (hT : |T| ≤ 51 / 100) (hSN : |SN| ≤ 1) (hCS : |CS| ≤ 1 / 32)
    (hd0 : |d0| ≤ 1 / 2048) (hd1 : |d1| ≤ 1 / 2 ^ 25) (hs0 : |s0| ≤ 1 / 8192)
    (hs1 : |s1| ≤ 1 / 2 ^ 28)
    (et2 : |t2 - T * T| ≤ 1 / 4503599627370496 * |T * T| + 1 / 2 ^ 199)
    (ecst : |cst - CS * T| ≤ 1 / 4503599627370496 * |CS * T| + 1 / 2 ^ 199)
    (em1 : |m1 - d1 * t2| ≤ 1 / 4503599627370496 * |d1 * t2| + 1 / 2 ^ 199)
    (ec : |c - (d0 + m1)| ≤ 1 / 4503599627370496 * |d0 + m1| + 1 / 2 ^ 199)
    (em2 : |m2 - s1 * t2| ≤ 1 / 4503599627370496 * |s1 * t2| + 1 / 2 ^ 199)
    (es : |s - (s0 + m2)| ≤ 1 / 4503599627370496 * |s0 + m2| + 1 / 2 ^ 199)
    (ea1 : |a1 - SN * t2| ≤ 1 / 4503599627370496 * |SN * t2| + 1 / 2 ^ 199)
    (ea2 : |a2 - a1 * c| ≤ 1 / 4503599627370496 * |a1 * c| + 1 / 2 ^ 199)
    (etc : |tc - (SN + a2)| ≤ 1 / 4503599627370496 * |SN + a2| + 1 / 2 ^ 199)
    (eb1 : |b1 - cst * t2| ≤ 1 / 4503599627370496 * |cst * t2| + 1 / 2 ^ 199)
    (eb2 : |b2 - b1 * s| ≤ 1 / 4503599627370496 * |b1 * s| + 1 / 2 ^ 199)
    (ets : |ts - (cst + b2)| ≤ 1 / 4503599627370496 * |cst + b2| + 1 / 2 ^ 199)
    (er : |r - (tc + ts)| ≤ 1 / 4503599627370496 * |tc + ts| + 1 / 2 ^ 199) :
    |r - crKR d0 d1 s0 s1 SN CS T| ≤ 1 / 2 ^ 49 * (|SN| + |CS * T|) + 1 / 2 ^ 190 := by
  unfold crKR
  generalize hEd : (1 : ℝ) / 2 ^ 199 = E at *
  have hU0 : (0 : ℝ) ≤ (1 / 4503599627370496 : ℝ) := by norm_num
  have hU1 : ((1 / 4503599627370496 : ℝ) : ℝ) ≤ 1 / 2 ^ 52 := by norm_num
  have hE0 : 0 ≤ E := by rw [← hEd]; positivity
  have hE1 : E ≤ 1 / 2 ^ 199 := by rw [← hEd]
  have h49 : (1 : ℝ) / 2 ^ 49 = 8 * (1 / 4503599627370496 : ℝ) := by norm_num
  have h190 : (1 : ℝ) / 2 ^ 190 = 512 * E := by rw [← hEd]; norm_num
  rw [h49, h190]
  set X2 := T * T with hX2
  set S := |SN| with hS
  set Q := |CS * T| with hQ
  have hX0 : 0 ≤ X2 := mul_self_nonneg T
  have hX : X2 ≤ 27 / 100 := by
    rw [hX2, ← abs_mul_abs_self]; nlinarith only [abs_nonneg T, hT]
  have hXa : |X2| = X2 := abs_of_nonneg hX0
  have hS0 : 0 ≤ S := abs_nonneg _
  have hQ0 : 0 ≤ Q := abs_nonneg _
  have hQ1 : Q ≤ 1 / 60 := by
    have := pm hCS hT; rw [hQ]; linarith only [this]
  rw [hXa] at et2
  -- products of the scales with small numbers
  have hUX : (1 / 4503599627370496 : ℝ) * X2 ≤ 27 / 100 * (1 / 4503599627370496 : ℝ) := by nlinarith only [hU0, hX]
  have hSX : S * X2 ≤ 27 / 100 * S := by nlinarith only [hS0, hX]
  have hSE : S * E ≤ E := by nlinarith only [hSN, hE0]
  have hQX : Q * X2 ≤ 27 / 100 * Q := by nlinarith only [hQ0, hX]
  have hQE : Q * E ≤ E := by nlinarith only [hQ1, hE0]
  have hUE : (1 / 4503599627370496 : ℝ) * E ≤ E := by nlinarith only [hU1, hE0]
  have hUS : (1 / 4503599627370496 : ℝ) * S ≤ (1 / 4503599627370496 : ℝ) := by nlinarith only [hSN, hU0]
  have hUU : (1 / 4503599627370496 : ℝ) * (1 / 4503599627370496 : ℝ) ≤ (1 / 4503599627370496 : ℝ) / 2 ^ 52 := by nlinarith only [hU1, hU0]
  have hUUS : (1 / 4503599627370496 : ℝ) * ((1 / 4503599627370496 : ℝ) * S) ≤ (1 / 4503599627370496 : ℝ) * S / 2 ^ 52 := by nlinarith only [hU1, hU0, hS0, mul_nonneg hU0 hS0]
  have hUUQ : (1 / 4503599627370496 : ℝ) * ((1 / 4503599627370496 : ℝ) * Q) ≤ (1 / 4503599627370496 : ℝ) * Q / 2 ^ 52 := by nlinarith only [hU1, hU0, hQ0, mul_nonneg hU0 hQ0]
  have ht2 : |t2| ≤ 28 / 100 := by
    have := abs_le_of_sub et2; rw [hXa] at this; linarith only [this, hX, hUX, hE1]
  -- the even polynomials
  have hm1 : |m1 - d1 * X2| ≤ 1 / 2 ^ 70 + 2 * E := by
    have h1 : |d1 * t2| ≤ 1 / 2 ^ 25 * (28 / 100) := pm hd1 ht2
    have h2 : |d1 * t2 - d1 * X2| ≤ 1 / 2 ^ 25 * ((1 / 4503599627370496 : ℝ) * X2 + E) := by
      rw [← mul_sub]; exact pm hd1 et2
    have h3 : (1 / 4503599627370496 : ℝ) * |d1 * t2| ≤ (1 / 4503599627370496 : ℝ) * (1 / 2 ^ 25 * (28 / 100)) := mul_le_mul_of_nonneg_left h1 hU0
    have e : m1 - d1 * X2 = (m1 - d1 * t2) + (d1 * t2 - d1 * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em1, h2, h3, hUX, hU1, hE0]
  have hCp : |d0 + d1 * X2| ≤ 1 / 2048 + 1 / 2 ^ 26 := by
    have : |d1 * X2| ≤ 1 / 2 ^ 25 * (27 / 100) := pm hd1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hd0])
  have hc : |c - (d0 + d1 * X2)| ≤ 1 / 2 ^ 62 + 6 * E := by
    have := err_rnd hU0 ec
      (show |(d0 + m1) - (d0 + d1 * X2)| ≤ 1 / 2 ^ 70 + 2 * E by
        rw [show d0 + m1 - (d0 + d1 * X2) = m1 - d1 * X2 by ring]; exact hm1)
    have h4 : (1 / 4503599627370496 : ℝ) * (|d0 + d1 * X2| + (1 / 2 ^ 70 + 2 * E)) ≤
        1 / 2 ^ 52 * (1 / 2048 + 1 / 2 ^ 26 + 1 / 2 ^ 70) + 2 * E := by
      nlinarith only [hU0, hU1, hCp, hUE, abs_nonneg (d0 + d1 * X2)]
    linarith only [this, h4, hE0, hE1]
  have hc1 : |c| ≤ 1 / 1024 := by have := abs_le_of_sub hc; linarith only [this, hCp, hE1]
  have hm2 : |m2 - s1 * X2| ≤ 1 / 2 ^ 70 + 2 * E := by
    have h1 : |s1 * t2| ≤ 1 / 2 ^ 28 * (28 / 100) := pm hs1 ht2
    have h2 : |s1 * t2 - s1 * X2| ≤ 1 / 2 ^ 28 * ((1 / 4503599627370496 : ℝ) * X2 + E) := by
      rw [← mul_sub]; exact pm hs1 et2
    have h3 : (1 / 4503599627370496 : ℝ) * |s1 * t2| ≤ (1 / 4503599627370496 : ℝ) * (1 / 2 ^ 28 * (28 / 100)) := mul_le_mul_of_nonneg_left h1 hU0
    have e : m2 - s1 * X2 = (m2 - s1 * t2) + (s1 * t2 - s1 * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [em2, h2, h3, hUX, hU1, hE0]
  have hSp : |s0 + s1 * X2| ≤ 1 / 8192 + 1 / 2 ^ 29 := by
    have : |s1 * X2| ≤ 1 / 2 ^ 28 * (27 / 100) := pm hs1 (by rw [hXa]; exact hX)
    exact (abs_add_le _ _).trans (by linarith only [this, hs0])
  have hs : |s - (s0 + s1 * X2)| ≤ 1 / 2 ^ 62 + 6 * E := by
    have := err_rnd hU0 es
      (show |(s0 + m2) - (s0 + s1 * X2)| ≤ 1 / 2 ^ 70 + 2 * E by
        rw [show s0 + m2 - (s0 + s1 * X2) = m2 - s1 * X2 by ring]; exact hm2)
    have h4 : (1 / 4503599627370496 : ℝ) * (|s0 + s1 * X2| + (1 / 2 ^ 70 + 2 * E)) ≤
        1 / 2 ^ 52 * (1 / 8192 + 1 / 2 ^ 29 + 1 / 2 ^ 70) + 2 * E := by
      nlinarith only [hU0, hU1, hSp, hUE, abs_nonneg (s0 + s1 * X2)]
    linarith only [this, h4, hE0, hE1]
  have hs1' : |s| ≤ 1 / 4096 := by have := abs_le_of_sub hs; linarith only [this, hSp, hE1]
  -- the sine-of-a part
  have ha1 : |a1 - SN * X2| ≤ (1 / 4503599627370496 : ℝ) * S + 2 * E := by
    have h1 : |SN * t2| ≤ S * (28 / 100) := pm (le_refl S) ht2
    have h2 : |SN * t2 - SN * X2| ≤ S * ((1 / 4503599627370496 : ℝ) * X2 + E) := by
      rw [← mul_sub]; exact pm (le_refl S) et2
    have h3 : (1 / 4503599627370496 : ℝ) * |SN * t2| ≤ (1 / 4503599627370496 : ℝ) * (S * (28 / 100)) := mul_le_mul_of_nonneg_left h1 hU0
    have h4 : S * ((1 / 4503599627370496 : ℝ) * X2) ≤ (1 / 4503599627370496 : ℝ) * (27 / 100 * S) := by nlinarith only [hSX, hU0]
    have e : a1 - SN * X2 = (a1 - SN * t2) + (SN * t2 - SN * X2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [h2, ea1, h3, h4, hSE, hS0]
  have hSNX : |SN * X2| ≤ 27 / 100 * S := by rw [abs_mul, hXa]; linarith only [hSX]
  have h4 : |SN * X2 * (d0 + d1 * X2)| ≤ S / 2048 := by
    have := pm hSNX hCp; linarith only [this, hS0]
  have ha2 : |a2 - SN * X2 * (d0 + d1 * X2)| ≤ (1 / 4503599627370496 : ℝ) * S / 256 + 8 * E := by
    have hm := err_mul ha1 hc hSNX hc1
    have := err_rnd hU0 ea2 hm
    have h5 : (1 / 4503599627370496 : ℝ) * (|SN * X2 * (d0 + d1 * X2)| + (((1 / 4503599627370496 : ℝ) * S + 2 * E) * (1 / 1024) +
        27 / 100 * S * (1 / 2 ^ 62 + 6 * E))) ≤ (1 / 4503599627370496 : ℝ) * S / 2048 + (1 / 4503599627370496 : ℝ) * S / 2 ^ 60 + E := by
      have h6 : (1 / 4503599627370496 : ℝ) * |SN * X2 * (d0 + d1 * X2)| ≤ (1 / 4503599627370496 : ℝ) * (S / 2048) := mul_le_mul_of_nonneg_left h4 hU0
      nlinarith only [h6, hUUS, hUE, hU1, hU0, hS0, hSE, mul_nonneg hU0 hS0, hE0,
        mul_le_mul_of_nonneg_left hSE hU0]
    have h7 : (1 / 4503599627370496 : ℝ) * S / 2 ^ 60 ≥ 0 := by positivity
    nlinarith only [this, h5, hSE, hU1, hS0, hE0, hU0, mul_nonneg hU0 hS0, hSN]
  have hTc : |SN + SN * X2 * (d0 + d1 * X2)| ≤ S * (1 + 1 / 2048) :=
    (abs_add_le _ _).trans (by linarith only [h4])
  have htc : |tc - (SN + SN * X2 * (d0 + d1 * X2))| ≤ 2 * (1 / 4503599627370496 : ℝ) * S + 20 * E := by
    have := err_rnd hU0 etc
      (show |(SN + a2) - (SN + SN * X2 * (d0 + d1 * X2))| ≤ (1 / 4503599627370496 : ℝ) * S / 256 + 8 * E by
        rw [show SN + a2 - (SN + SN * X2 * (d0 + d1 * X2)) = a2 - SN * X2 * (d0 + d1 * X2) by ring]
        exact ha2)
    have h5 : (1 / 4503599627370496 : ℝ) * (|SN + SN * X2 * (d0 + d1 * X2)| + ((1 / 4503599627370496 : ℝ) * S / 256 + 8 * E)) ≤
        (1 / 4503599627370496 : ℝ) * (S * (1 + 1 / 2048)) + (1 / 4503599627370496 : ℝ) * S / 2 ^ 52 + 8 * E := by
      have h6 := mul_le_mul_of_nonneg_left hTc hU0
      nlinarith only [h6, hUUS, hUE, hU0, hS0, hE0]
    nlinarith only [this, h5, hS0, hU0, mul_nonneg hU0 hS0, hE0]
  -- the cosine-of-a part
  have hCTX : |CS * T * X2| ≤ 27 / 100 * Q := by rw [abs_mul, hXa]; linarith only [hQX]
  have hb1 : |b1 - CS * T * X2| ≤ (1 / 4503599627370496 : ℝ) * Q + 4 * E := by
    have hm := err_mul ecst et2 (le_refl Q) ht2
    have := err_rnd hU0 eb1 hm
    have h5 : (1 / 4503599627370496 : ℝ) * (|CS * T * X2| + (((1 / 4503599627370496 : ℝ) * Q + E) * (28 / 100) + Q * ((1 / 4503599627370496 : ℝ) * X2 + E))) ≤
        (1 / 4503599627370496 : ℝ) * Q * (27 / 100) + (1 / 4503599627370496 : ℝ) * Q / 2 ^ 52 + E := by
      have h6 := mul_le_mul_of_nonneg_left hCTX hU0
      nlinarith only [h6, hUUQ, hUE, hU0, hU1, hQ0, hQE, hX0, hX, mul_nonneg hU0 hQ0,
        mul_le_mul_of_nonneg_left hQE hU0, mul_le_mul_of_nonneg_left hQX hU0,
        mul_le_mul_of_nonneg_left hUX hQ0]
    nlinarith only [this, h5, hQ0, hU0, mul_nonneg hU0 hQ0, hE0, hQE, hQX,
      mul_le_mul_of_nonneg_left hQX hU0]
  have h5 : |CS * T * X2 * (s0 + s1 * X2)| ≤ Q / 8192 := by
    have := pm hCTX hSp; linarith only [this, hQ0]
  have hb2 : |b2 - CS * T * X2 * (s0 + s1 * X2)| ≤ (1 / 4503599627370496 : ℝ) * Q / 256 + 8 * E := by
    have hm := err_mul hb1 hs hCTX hs1'
    have := err_rnd hU0 eb2 hm
    have h6 : (1 / 4503599627370496 : ℝ) * (|CS * T * X2 * (s0 + s1 * X2)| + (((1 / 4503599627370496 : ℝ) * Q + 4 * E) * (1 / 4096) +
        27 / 100 * Q * (1 / 2 ^ 62 + 6 * E))) ≤ (1 / 4503599627370496 : ℝ) * Q / 8192 + (1 / 4503599627370496 : ℝ) * Q / 2 ^ 60 + E := by
      have h7 := mul_le_mul_of_nonneg_left h5 hU0
      nlinarith only [h7, hUUQ, hUE, hU1, hU0, hQ0, hQE, mul_nonneg hU0 hQ0, hE0,
        mul_le_mul_of_nonneg_left hQE hU0]
    nlinarith only [this, h6, hQE, hU1, hQ0, hE0, hU0, mul_nonneg hU0 hQ0]
  have hts : |ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤ 3 * (1 / 4503599627370496 : ℝ) * Q + 20 * E := by
    have := err_rnd hU0 ets
      (show |(cst + b2) - (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
          (1 / 4503599627370496 : ℝ) * Q * (1 + 1 / 256) + 9 * E by
        rw [show cst + b2 - (CS * T + CS * T * X2 * (s0 + s1 * X2)) =
          (cst - CS * T) + (b2 - CS * T * X2 * (s0 + s1 * X2)) by ring]
        refine (abs_add_le _ _).trans ?_
        linarith only [ecst, hb2, hQ0, hE0])
    have hTs : |CS * T + CS * T * X2 * (s0 + s1 * X2)| ≤ Q * (1 + 1 / 8192) :=
      (abs_add_le _ _).trans (by linarith only [h5, hQ0])
    have h6 : (1 / 4503599627370496 : ℝ) * (|CS * T + CS * T * X2 * (s0 + s1 * X2)| + ((1 / 4503599627370496 : ℝ) * Q * (1 + 1 / 256) + 9 * E)) ≤
        (1 / 4503599627370496 : ℝ) * (Q * (1 + 1 / 8192)) + 2 * (1 / 4503599627370496 : ℝ) * Q / 2 ^ 52 + 9 * E := by
      have h7 := mul_le_mul_of_nonneg_left hTs hU0
      nlinarith only [h7, hUUQ, hUE, hU0, hQ0, hE0]
    nlinarith only [this, h6, hQ0, hU0, mul_nonneg hU0 hQ0, hE0]
  -- the sum
  have hsum := err_rnd hU0 er
    (show |(tc + ts) - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2)))| ≤
        2 * (1 / 4503599627370496 : ℝ) * S + 3 * (1 / 4503599627370496 : ℝ) * Q + 40 * E by
      rw [show tc + ts - (SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2))) =
        (tc - (SN + SN * X2 * (d0 + d1 * X2))) + (ts - (CS * T + CS * T * X2 * (s0 + s1 * X2))) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [htc, hts])
  have hF : |SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2))| ≤
      S * (1 + 1 / 2048) + Q * (1 + 1 / 8192) := by
    refine (abs_add_le _ _).trans ?_
    have : |CS * T + CS * T * X2 * (s0 + s1 * X2)| ≤ Q * (1 + 1 / 8192) :=
      (abs_add_le _ _).trans (by linarith only [h5, hQ0])
    linarith only [hTc, this]
  have h6 : (1 / 4503599627370496 : ℝ) * (|SN + SN * X2 * (d0 + d1 * X2) + (CS * T + CS * T * X2 * (s0 + s1 * X2))| +
      (2 * (1 / 4503599627370496 : ℝ) * S + 3 * (1 / 4503599627370496 : ℝ) * Q + 40 * E)) ≤
      (1 / 4503599627370496 : ℝ) * (S * (1 + 1 / 2048) + Q * (1 + 1 / 8192)) + 3 * (1 / 4503599627370496 : ℝ) * S / 2 ^ 52 + 3 * (1 / 4503599627370496 : ℝ) * Q / 2 ^ 52 + 40 * E := by
    have h7 := mul_le_mul_of_nonneg_left hF hU0
    nlinarith only [h7, hUUS, hUUQ, hUE, hU0, hS0, hQ0, hE0]
  nlinarith only [hsum, h6, hS0, hQ0, hU0, mul_nonneg hU0 hS0, mul_nonneg hU0 hQ0, hE0]

end Mathri.Pi
