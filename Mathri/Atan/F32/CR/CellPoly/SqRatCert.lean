/-
Integer certificates for N(w) - P(w) D(w) and D(w). Each list uses
the scale 2^66. The two residuals have scale 2^132.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqRatData
public import Mathri.Atan.F64.P0.SqPoly

@[expose] public section

namespace Mathri.Atan.SqRat

open Mathri.Atan.F64.P0.SqData Mathri.Sinh Mathri.F64

def zN : List ℤ := [
  12297829382473037824,
  -21839262309178413056,
  11761205705472419840,
  -1868976916496995584,
  18967659857075144]

def zD : List ℤ := [
  73786976294838206464,
  -164239713187735535616,
  124710736515644276736,
  -36791663450013143040,
  3300279200288905216]

def zP : List ℤ := [
  12297829382473033728,
  5534023222117056512,
  3294061441146137088,
  2241791850157048064,
  1650772737363799296,
  1280435427226412288,
  1030009974841245056,
  856759283229977216,
  687063256432906752,
  798867912720211968,
  -145822368848694080,
  2249690099203926784,
  -2454116815420557824,
  2776886323285000192]

def residual : List ℤ := zadd (zmul [2 ^ 66] zN) (zmul [-1] (zmul zP zD))

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

-- |N − PD| ≤ (51/64)·2^-52
theorem plusOK : zboxes (zscale 10 (zadd [51 * 2 ^ 74] residual)) 128 = true := by
  decide +kernel

theorem minusOK : zboxes (zscale 10 (zadd [51 * 2 ^ 74] (zmul [-1] residual))) 128 = true := by
  decide +kernel

theorem lowerOK : zboxes (zscale 7 (zadd [-(69 * 2 ^ 59)] zD)) 16 = true := by
  decide +kernel

private theorem zevN (x : ℝ) : zev zN x = 2 ^ 66 * nVal x := by
  norm_num [zN, zev, nVal, n0_spec.2, n1_spec.2, n2_spec.2, n3_spec.2, n4_spec.2]
  ring

private theorem zevD (x : ℝ) : zev zD x = 2 ^ 66 * dVal x := by
  norm_num [zD, zev, dVal, d0_spec.2, d1_spec.2, d2_spec.2, d3_spec.2, d4_spec.2]
  ring

private theorem zevP (x : ℝ) : zev zP x = 2 ^ 66 * hb sqP x := by
  norm_num [zP, zev, hb, sqP, sqT]
  ring


theorem approx {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) :
    |nVal x - hb sqP x * dVal x| ≤ 4 / 5 / 2 ^ 52 ∧ 69 / 128 ≤ dVal x := by
  have r : zev residual x = 2 ^ 132 * (nVal x - hb sqP x * dVal x) := by
    rw [residual, zev_add, zev_mul, zev_mul, zev_mul, zevN, zevD, zevP]
    norm_num [zev]
    ring
  have a := zpos (by decide) plusOK h0 (by norm_num; exact h1)
  have b := zpos (by decide) minusOK h0 (by norm_num; exact h1)
  have c := zpos (by decide) lowerOK h0 (by norm_num; exact h1)
  rw [zev_add, r] at a
  rw [zev_add, zev_mul, r] at b
  rw [zev_add, zevD] at c
  norm_num [zev] at a b c
  exact ⟨abs_le.mpr ⟨by linarith only [a], by linarith only [b]⟩, by linarith only [c]⟩

end Mathri.Atan.SqRat
