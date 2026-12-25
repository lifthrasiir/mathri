/-
The binary64 kernel within 4 ulps (`Mathri.Sin.d2Ker`) without FMA, for `sinpi` and `cospi`: the
same table and polynomials, each multiply-add in two roundings,

    a1 = sh·pc + sl;  a2 = cl·rh + a1;  a3 = rl + ps
    a4 = ch·a3 + a2;  a5 = ch·rh + a4

and the result is `sh + a5`. The product `ch·rh` now rounds on its own before `a5`, which costs
another `2^-53·|rh|`: the sum is within `2^-58·|sin a| + (2^-52 + 2^-57)·|rh| + 2^-118` of
`sin(a + rh + rl)` (`d2nK_real`). `Mathri.Sin.d1_rel` bounds `|rh|` by `2·|sin x|`, too loose for
this; near `kπ/128` the sine is at least `0.985·|r|` (`sin_ge_sharp`), so `|rh| ≤ 1.02·|sin x|`
(`d1_rel_sharp`), and the kernel is within `3.5·2^-53·|sin x|` (`d2nKer_rel`): within 4 ulps.
-/
module

public import Mathri.Sin.F64.P9.Kernel
public import Mathri.Sin.F64.FnIR
import Mathri.Sin.F64.Approx
import Mathri.Sin.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `sin` near a multiple of `π/128`: no multiple of `π` is nearer than `0.99·|r|`, and there
`sin` is at least `0.985·|r|`. -/
private theorem sin_ge_sharp (k : ℤ) {r : ℝ} (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) :
    985 / 1000 * |r| ≤ |Real.sin (k * Real.pi / 128 + r)| := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  obtain ⟨m, hy2, hs⟩ : ∃ m : ℤ, |k * Real.pi / 128 + r - m * Real.pi| ≤ Real.pi / 2 ∧
      |Real.sin (k * Real.pi / 128 + r)| = |Real.sin (k * Real.pi / 128 + r - m * Real.pi)| := by
    refine ⟨round ((k * Real.pi / 128 + r) / Real.pi), ?_, ?_⟩
    · have h := abs_sub_round ((k * Real.pi / 128 + r) / Real.pi)
      have e : k * Real.pi / 128 + r - round ((k * Real.pi / 128 + r) / Real.pi) * Real.pi =
          ((k * Real.pi / 128 + r) / Real.pi - round ((k * Real.pi / 128 + r) / Real.pi)) *
            Real.pi := by field_simp
      rw [e, abs_mul, abs_of_pos hpi]
      have := mul_le_mul_of_nonneg_right h hpi.le
      linarith only [this]
    · rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hr0 := abs_nonneg r
  have hz : 99 / 100 * |r| ≤ |k * Real.pi / 128 + r - m * Real.pi| := by
    have e : k * Real.pi / 128 + r - m * Real.pi = ((k - 128 * m : ℤ) : ℝ) * (Real.pi / 128) + r := by
      push_cast; ring
    rw [e]
    by_cases hn : k - 128 * m = 0
    · rw [hn, Int.cast_zero, zero_mul, zero_add]
      linarith only [hr0]
    · have h1 : (1 : ℝ) ≤ |((k - 128 * m : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      have h2 : Real.pi / 128 ≤ |((k - 128 * m : ℤ) : ℝ) * (Real.pi / 128)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
        exact le_mul_of_one_le_left (by positivity) h1
      have h3 := abs_sub_abs_le_abs_sub (((k - 128 * m : ℤ) : ℝ) * (Real.pi / 128)) (-r)
      rw [sub_neg_eq_add, abs_neg] at h3
      linarith only [h2, h3, hr, hpi]
  rw [hs]
  generalize k * Real.pi / 128 + r - m * Real.pi = y at hy2 hz
  have hsy : Real.sin |y| ≤ |Real.sin y| := by
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]; exact le_abs_self _
    · rw [abs_of_nonpos h0, Real.sin_neg]; exact neg_le_abs _
  refine le_trans ?_ hsy
  rcases le_or_gt |y| (1 / 8) with hs8 | hs8
  · rcases eq_or_lt_of_le (abs_nonneg y) with h0 | h0
    · rw [← h0] at hz; rw [← h0, Real.sin_zero]; linarith only [hz, hr0]
    · have h1 := Real.sin_gt_sub_cube h0
      have hyy : |y| * |y| ≤ 1 / 64 := by
        have := mul_le_mul hs8 hs8 (abs_nonneg y) (by norm_num); linarith only [this]
      have h2 : |y| ^ 3 / 6 ≤ |y| / 256 := by
        have := mul_le_mul_of_nonneg_left hyy (abs_nonneg y)
        rw [show |y| ^ 3 = |y| * (|y| * |y|) by ring]; linarith only [this, abs_nonneg y]
      linarith only [h1, h2, hz, hr0]
  · have h1 := Real.mul_le_sin (abs_nonneg y) hy2
    have h2pi : 63 / 100 ≤ 2 / Real.pi := by rw [le_div_iff₀ hpi]; linarith only [hpi4]
    have h2 := mul_le_mul_of_nonneg_right h2pi (abs_nonneg y)
    linarith only [h1, h2, hs8, hr, hpi4]

/-- **A kernel's error, relative, with the sharp bound of `|h|`**: as `Mathri.Sin.d1_rel`, but
`|h| ≤ 1.02·|sin X|`. -/
private theorem d1_rel_sharp {k : ℤ} {X r δ h l v A B c ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : |v - Real.sin (k * Real.pi / 128 + (h + l))| ≤ A * |Real.sin (k * Real.pi / 128)| + B * |h| + c)
    (hc : c ≤ 1 / 2 ^ 118) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hred : |h + l - r| ≤ δ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 50) (hδ : δ ≤ ε * |r| + 1 / 2 ^ 120)
    (hlow : 1 / 2 ^ 61 ≤ |Real.sin X|) :
    |v - Real.sin X| ≤ (3 * A + 102 / 100 * B + 2 * ε + 1 / 2 ^ 56) * |Real.sin X| := by
  set a := k * Real.pi / 128 with ha
  have hge : 985 / 1000 * |r| ≤ |Real.sin (a + r)| := sin_ge_sharp k hr
  rw [hX] at hlow ⊢
  set s := Real.sin (a + r) with hs
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have hS : |Real.sin a| ≤ 3 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge, hs0]
  have hεr : ε * |r| ≤ ε * (200 / 197 * |s|) :=
    mul_le_mul_of_nonneg_left (by linarith only [hge]) hε0
  have hεs : ε * |s| ≤ 1 / 2 ^ 50 * |s| := mul_le_mul_of_nonneg_right hε hs0
  have hεs0 : 0 ≤ ε * |s| := mul_nonneg hε0 hs0
  have hδs : δ ≤ 2 * ε * |s| + 1 / 2 ^ 59 * |s| := by
    linarith only [hδ, hεr, hεs0, hlow]
  have hH : |h| ≤ 102 / 100 * |s| := by
    have e : h = (h + l - r) + r - l := by ring
    have h1 : |h| ≤ δ + |r| + |l| := by
      calc |h| = |(h + l - r) + r - l| := by rw [← e]
        _ ≤ |(h + l - r) + r| + |l| := abs_sub _ _
        _ ≤ _ := by linarith only [abs_add_le (h + l - r) r, hred]
    linarith only [h1, hl, hδs, hεs, hge, hlow, abs_nonneg h]
  have hsin : |Real.sin (a + (h + l)) - s| ≤ δ := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [show a + (h + l) - (a + r) = h + l - r by ring]; exact hred
  have e1 : A * |Real.sin a| ≤ A * (3 * |s|) := mul_le_mul_of_nonneg_left hS hA
  have e2 : B * |h| ≤ B * (102 / 100 * |s|) := mul_le_mul_of_nonneg_left hH hB
  have e : v - s = (v - Real.sin (a + (h + l))) + (Real.sin (a + (h + l)) - s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : (3 * A + 102 / 100 * B + 2 * ε + 1 / 2 ^ 56) * |s| =
      A * (3 * |s|) + B * (102 / 100 * |s|) + 2 * ε * |s| + 1 / 2 ^ 56 * |s| := by ring
  rw [this]
  linarith only [hv, hsin, e1, e2, hδs, hc, hlow]

set_option maxHeartbeats 2000000 in
/-- The rounding error of the `p = 2` kernel without FMA, on real numbers: each hypothesis `e*` is
one operation. -/
private theorem d2nK_real {S C SH SL CH CL h l pc ps m1 a1 m2 a2 a3 m4 a4 m5 a5 εt εc εs : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60) (hεc0 : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs0 : 0 ≤ εs)
    (hεs1 : εs ≤ 1 / 2 ^ 52)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hpc : |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (em1 : |m1 - SH * pc| ≤ u * |SH * pc| + η)
    (ea1 : |a1 - (m1 + SL)| ≤ u * |m1 + SL| + η)
    (em2 : |m2 - CL * h| ≤ u * |CL * h| + η)
    (ea2 : |a2 - (m2 + a1)| ≤ u * |m2 + a1| + η)
    (ea3 : |a3 - (l + ps)| ≤ u * |l + ps| + η)
    (em4 : |m4 - CH * a3| ≤ u * |CH * a3| + η)
    (ea4 : |a4 - (m4 + a2)| ≤ u * |m4 + a2| + η)
    (em5 : |m5 - CH * h| ≤ u * |CH * h| + η)
    (ea5 : |a5 - (m5 + a4)| ≤ u * |m5 + a4| + η) :
    |SH + a5 - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 58 * |S| + (1 / 2 ^ 52 + 1 / 2 ^ 57) * |h| + 1 / 2 ^ 118 := by
  obtain ⟨happ, hBA, hpc1, hps1⟩ := d1_approx hS hC hSL hCL hεt1 hεc0 (hεc1.trans (by norm_num))
    hεs0 (hεs1.trans (by norm_num)) htS htC hh hl hpc hpcb hps hpsb
  replace em1 := weaken_η em1; replace ea1 := weaken_η ea1; replace em2 := weaken_η em2
  replace ea2 := weaken_η ea2; replace ea3 := weaken_η ea3; replace em4 := weaken_η em4
  replace ea4 := weaken_η ea4; replace em5 := weaken_η em5; replace ea5 := weaken_η ea5
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hA0 : 0 ≤ |S| := abs_nonneg S
  -- the magnitudes before each rounding
  have hSHpc : |SH * pc| ≤ 1 / 12000 * |SH| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpc1 hB0
  have hm1 : |m1| ≤ 1 / 11900 * |SH| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em1; linarith only [this, em1, hSHpc, hB0]
  have hm1s : |m1 + SL| ≤ 1 / 11000 * |SH| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hm1, hSL, hB0])
  have ha1 : |a1| ≤ 1 / 10000 * |SH| + 3 / 2 ^ 200 := by
    have := abs_le_of_sub ea1; linarith only [this, ea1, hm1s, hB0]
  have hCLh : |CL * h| ≤ 1 / 2 ^ 52 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL hH0
  have hm2 : |m2| ≤ 1 / 2 ^ 51 * |h| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em2; linarith only [this, em2, hCLh, hH0]
  have hm2s : |m2 + a1| ≤ 1 / 2 ^ 51 * |h| + 1 / 10000 * |SH| + 4 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hm2, ha1])
  have ha2 : |a2| ≤ 1 / 2 ^ 50 * |h| + 1 / 9000 * |SH| + 6 / 2 ^ 200 := by
    have := abs_le_of_sub ea2; linarith only [this, ea2, hm2s, hB0, hH0]
  have hm3 : |l + ps| ≤ 1 / 20000 * |h| + 1 / 2 ^ 70 + 1 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith only [hl, hps1, hH0])
  have ha3 : |a3| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by
    have := abs_le_of_sub ea3; linarith only [this, ea3, hm3, hH0]
  have hCa3 : |CH * a3| ≤ 1 / 19000 * |h| + 2 / 2 ^ 70 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans ha3
  have hm4 : |m4| ≤ 1 / 18500 * |h| + 3 / 2 ^ 70 := by
    have := abs_le_of_sub em4; linarith only [this, em4, hCa3, hH0]
  have hm4s : |m4 + a2| ≤ 1 / 18000 * |h| + 1 / 9000 * |SH| + 4 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [hm4, ha2, hH0, hB0])
  have ha4 : |a4| ≤ 1 / 17000 * |h| + 1 / 8000 * |SH| + 5 / 2 ^ 70 := by
    have := abs_le_of_sub ea4; linarith only [this, ea4, hm4s, hB0, hH0]
  have hCHh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  have hm5 : |m5| ≤ 10001 / 10000 * |h| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em5; linarith only [this, em5, hCHh, hH0]
  have hm5s : |m5 + a4| ≤ 10002 / 10000 * |h| + 1 / 8000 * |SH| + 6 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [hm5, ha4, hH0, hB0])
  -- the roundings, summed
  have hround : |a5 - (CH * h + CH * (l + ps) + CL * h + SH * pc + SL)| ≤
      1 / 2 ^ 52 * |h| + 1 / 2 ^ 64 * |h| + 1 / 2 ^ 62 * |SH| + 1 / 2 ^ 119 := by
    have e : a5 - (CH * h + CH * (l + ps) + CL * h + SH * pc + SL) =
        (a5 - (m5 + a4)) + (m5 - CH * h) + (a4 - (m4 + a2)) + (m4 - CH * a3) +
          CH * (a3 - (l + ps)) + (a2 - (m2 + a1)) + (m2 - CL * h) + (a1 - (m1 + SL)) +
          (m1 - SH * pc) := by ring
    rw [e]
    have hCa : |CH * (a3 - (l + ps))| ≤ |a3 - (l + ps)| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ea5 em5)) ea4))
      em4)) hCa)) ea2)) em2)) ea1)) em1) |>.trans ?_
    linarith only [ea3, hm5s, hCHh, hm4s, hCa3, hm3, hm2s, hCLh, hm1s, hSHpc, hB0, hH0]
  have hSH2 : 1 / 2 ^ 62 * |SH| ≤ 1 / 2 ^ 61 * |S| := by linarith only [hBA]
  have e : SH + a5 - (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (a5 - (CH * h + CH * (l + ps) + CL * h + SH * pc + SL)) +
        (SH + SL + CH * h + CL * h + SH * pc + CH * ps + CH * l -
          (S * Real.cos (h + l) + C * Real.sin (h + l))) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hc : εc / 6400 * |S| ≤ 1 / 2 ^ 52 / 6400 * |S| :=
    mul_le_mul_of_nonneg_right (by linarith only [hεc1]) hA0
  have hs : εs / 6400 * |h| ≤ 1 / 2 ^ 52 / 6400 * |h| :=
    mul_le_mul_of_nonneg_right (by linarith only [hεs1]) hH0
  have e1 : (1 / 2 ^ 59 + εc / 6400) * |S| + (1 / 2 ^ 59 + εs / 6400) * |h| =
      1 / 2 ^ 59 * |S| + 1 / 2 ^ 59 * |h| + εc / 6400 * |S| + εs / 6400 * |h| := by ring
  rw [e1] at happ
  have e2 : (1 / 2 ^ 52 + 1 / 2 ^ 57) * |h| = 1 / 2 ^ 52 * |h| + 1 / 2 ^ 57 * |h| := by ring
  rw [e2]
  linarith only [hround, happ, hSH2, hc, hs, hA0, hH0]

/-- The `p = 2` kernel without FMA, without its last addition: `a5`; the result is `sh + a5`. -/
def d2nKS (S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64) : Binary64 :=
  let z := rh * rh
  let ps := (rh * z) * (z * (z * S3 + S2) + S1)
  let pc := z * (z * (z * C3 + C2) + MH)
  ch * rh + (ch * (rl + ps) + (cl * rh + (sh * pc + sl)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The `p = 2` kernel program without FMA against `sin(a + rh + rl)`. -/
private theorem d2nK_round {S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64} {S C εt εc εs : ℝ}
    (fS1 : Fin64 S1) (fS2 : Fin64 S2) (fS3 : Fin64 S3) (fC2 : Fin64 C2) (fC3 : Fin64 C3)
    (fMH : Fin64 MH) (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl)
    (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |val S1| ≤ 1 / 5) (hS2 : |val S2| ≤ 1 / 64) (hS3 : |val S3| ≤ 1 / 1024)
    (hC2 : |val C2| ≤ 1 / 16) (hC3 : |val C3| ≤ 1 / 256) (hMH : val MH = -1 / 2)
    (hεc : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (hpolyc : |Real.cos (val rh) - 1 - val rh * val rh *
      (-1 / 2 + val rh * val rh * (val C2 + val rh * val rh * val C3))| ≤ εc * (val rh * val rh))
    (hpolys : |Real.sin (val rh) - val rh - val rh * (val rh * val rh) *
      (val S1 + val rh * val rh * (val S2 + val rh * val rh * val S3))| ≤
        εs * (|val rh| * (val rh * val rh)))
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + val sl - S| ≤ εt * |S|) (htC : |val ch + val cl - C| ≤ εt)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70) :
    Fin64 (d2nKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl) ∧
      |val sh + val (d2nKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl) -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 58 * |S| + (1 / 2 ^ 52 + 1 / 2 ^ 57) * |val rh| + 1 / 2 ^ 118 := by
  dsimp only [d2nKS]
  have h1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) h1
    linarith only [this, hl]
  have b1 : |val S1| ≤ 1 := hS1.trans (by norm_num)
  have b2 : |val S2| ≤ 1 := hS2.trans (by norm_num)
  have b3 : |val S3| ≤ 1 := hS3.trans (by norm_num)
  have c2 : |val C2| ≤ 1 := hC2.trans (by norm_num)
  have c3 : |val C3| ≤ 1 := hC3.trans (by norm_num)
  have mh : |val MH| ≤ 1 := by rw [hMH]; norm_num
  have hSL1 : |val sl| ≤ 1 := hSL.trans (by
    have := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52) hSH; linarith only [this])
  have hCL1 : |val cl| ≤ 1 := hCL.trans (by norm_num)
  -- the polynomials, each step in two roundings
  obtain ⟨fz, ez, bz⟩ := rn_mul frh frh h1 h1 (by norm_num)
  obtain ⟨fzs3, ezs3, bzs3⟩ := rn_mul fz fS3 bz b3 (by norm_num)
  obtain ⟨fq2, eq2, bq2⟩ := rn_add fzs3 fS2 bzs3 b2 (by norm_num)
  obtain ⟨fzq2, ezq2, bzq2⟩ := rn_mul fz fq2 bz bq2 (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_add fzq2 fS1 bzq2 b1 (by norm_num)
  obtain ⟨frz, erz, brz⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fps, eps, bps⟩ := rn_mul frz fq1 brz bq1 (by norm_num)
  obtain ⟨fzc3, ezc3, bzc3⟩ := rn_mul fz fC3 bz c3 (by norm_num)
  obtain ⟨fc2, ec2, bc2⟩ := rn_add fzc3 fC2 bzc3 c2 (by norm_num)
  obtain ⟨fzc2, ezc2, bzc2⟩ := rn_mul fz fc2 bz bc2 (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_add fzc2 fMH bzc2 mh (by norm_num)
  obtain ⟨fpc, epc, bpc⟩ := rn_mul fz fc1 bz bc1 (by norm_num)
  rw [hMH] at ec1
  obtain ⟨hpc, hpcb⟩ := Mathri.NoFma.nf_cos_poly hh hC2 hC3 hεc ez
    (Mathri.NoFma.two_step ezc3 ec2) (Mathri.NoFma.two_step ezc2 ec1) epc hpolyc
  obtain ⟨hps, hpsb⟩ := Mathri.NoFma.nf_sin_poly hh hS1 hS2 hS3 hεs ez erz
    (Mathri.NoFma.two_step ezs3 eq2) (Mathri.NoFma.two_step ezq2 eq1) eps hpolys
  -- the tail
  obtain ⟨fm1, em1, bm1⟩ := rn_mul fsh fpc hSH bpc (by norm_num)
  obtain ⟨fa1, ea1, ba1⟩ := rn_add fm1 fsl bm1 hSL1 (by norm_num)
  obtain ⟨fm2, em2, bm2⟩ := rn_mul fcl frh hCL1 h1 (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_add fm2 fa1 bm2 ba1 (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rn_add frl fps hl1 bps (by norm_num)
  obtain ⟨fm4, em4, bm4⟩ := rn_mul fch fa3 hCH ba3 (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rn_add fm4 fa2 bm4 ba2 (by norm_num)
  obtain ⟨fm5, em5, bm5⟩ := rn_mul fch frh hCH h1 (by norm_num)
  obtain ⟨fa5, ea5, -⟩ := rn_add fm5 fa4 bm5 ba4 (by norm_num)
  exact ⟨fa5, d2nK_real hS hC hCH hSL hCL hεt1 hεc hεc1 hεs hεs1 htS htC hh hl hpc hpcb hps hpsb
    em1 ea1 em2 ea2 ea3 em4 ea4 em5 ea5⟩

/-- The `p = 2` kernel without FMA at the table entry `i mod 256`. -/
def d2nKer (ws : List (BitVec 64)) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  let sh : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat
  sh + d2nKS (ExecFloat.Binary.ofNatBits wS1) (ExecFloat.Binary.ofNatBits wS2)
    (ExecFloat.Binary.ofNatBits wS3) (ExecFloat.Binary.ofNatBits wC2) (ExecFloat.Binary.ofNatBits wC3)
    (ExecFloat.Binary.ofNatBits wNH) sh
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh rl

/-- **The `p = 2` kernel without FMA is within `3.5·2^-53·|sin X|`.** -/
theorem d2nKer_rel {T : D1Tab} (hok : T.ok = true) :
    D1KerRel (d2nKer T.ws) (1 / 2 ^ 62) (7 / 2 ^ 54) := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  obtain ⟨⟨f0, f1, f2, f3⟩, hS, hC⟩ := d1Tab_spec hok hj
  have hK : (K % 256).toNat = i.toNat % 256 := by omega
  obtain ⟨hsK, hcK⟩ := sincos_mod256 K
  rw [hK] at hsK hcK
  rw [← hsK] at hS; rw [← hcK] at hC
  obtain ⟨hSH, hSL, -, htS⟩ := hS
  obtain ⟨hCH, hCL, -, htC⟩ := hC
  obtain ⟨⟨fS1, vS1⟩, ⟨fS2, vS2⟩, ⟨fS3, vS3⟩, ⟨fC2, vC2⟩, ⟨fC3, vC3⟩⟩ := d1_coeffs
  obtain ⟨-, -, -, -, ⟨fMH, vMH⟩⟩ := d1PHF_consts
  have e0 := d1_idx4 i 0 (by norm_num)
  have e1 := d1_idx4 i 1 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  have e3 := d1_idx4 i 3 (by norm_num)
  simp only [add_zero] at e0 e1 e2 e3
  rw [BitVec.add_zero] at e0
  unfold d2nKer
  simp only [hlen, e0, e1, e2, e3]
  simp only [add_zero] at f0 hSH hSL htS
  obtain ⟨fa5, hk⟩ := d2nK_round (εt := 1 / 2 ^ 60) (εc := 1 / 2 ^ 52) (εs := 1 / 2 ^ 52) fS1 fS2
    fS3 fC2 fC3 fMH f0 f1 f2 f3 frh frl (by rw [vS1]; unfold d1S1; push_cast; norm_num [abs_le])
    (by rw [vS2]; unfold d1S2; push_cast; norm_num [abs_le])
    (by rw [vS3]; unfold d1S3; push_cast; norm_num [abs_le])
    (by rw [vC2]; unfold d1C2; push_cast; norm_num [abs_le])
    (by rw [vC3]; unfold d1C3; push_cast; norm_num [abs_le]) (by rw [vMH]; push_cast; ring)
    (by norm_num) le_rfl (by norm_num) le_rfl (by rw [vC2, vC3]; exact d1_polyc hh)
    (by rw [vS1, vS2, vS3]; exact d1_polys hh) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    hSH hCH hSL hCL le_rfl htS htC hh hl
  generalize d2nKS _ _ _ _ _ _ _ _ _ _ rh rl = a5 at fa5 hk ⊢
  rw [← Real.sin_add] at hk
  have hrel := d1_rel_sharp (ε := 1 / 2 ^ 62) (by norm_num) (by norm_num) hk le_rfl hl hX hr hred
    (by norm_num) (by norm_num) (by linarith only [hred]) hlow
  have hrel' : |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256)) 0).toNat : Binary64) +
      val a5 - Real.sin X| ≤ 6 / 5 * (1 / 2 ^ 52) * |Real.sin X| :=
    hrel.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have hsX : |Real.sin X| ≤ 1 := Real.abs_sin_le_one X
  have hsum : |val (ExecFloat.Binary.ofNatBits (T.ws.getD (4 * (i.toNat % 256)) 0).toNat : Binary64) +
      val a5| ≤ 2 := by
    have h1 := abs_le_of_sub hrel'
    have h2 : 6 / 5 * (1 / 2 ^ 52) * |Real.sin X| ≤ 1 :=
      (mul_le_of_le_one_right (by norm_num) hsX).trans (by norm_num)
    linarith only [h1, h2, hsX]
  have fsum := add_fin f0 fa5 (hsum.trans (le_trans (by norm_num) two64_le))
  refine ⟨fsum, ?_⟩
  rw [add_val fsum]
  refine (rel_round64 hrel' hlow).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num

/-- **The `p = 2` kernel without FMA is within 4 ulps.** -/
theorem d2nKer_ok {T : D1Tab} (hok : T.ok = true) : D1KerOK (d2nKer T.ws) 2 (1 / 2 ^ 62) :=
  d1KerRel_ok (d2nKer_rel hok) (by norm_num)

/-- The kernel as a program, in the context `[rl, rh, i, …]`. -/
def d2nKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Kernel without FMA: sin(i*pi/128 + rh + rl) from the table row i mod 256, sin and \
      cos of i*pi/128 as sh + sl and ch + cl.") <|
    .let_ "j" (.shl (v# 2) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "\nps ~ sin rh - rh and pc ~ cos rh - 1; the result is sh + ch*rh plus the small \
      terms.") <|
    .let_ "z" (.mul64 (v# 6) (v# 6))
  (.let_ "ps" (.mul64 (.mul64 (v# 7) (v# 0))
    (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wS3)) (.f64 wS2))) (.f64 wS1)))
  (.let_ "pc" (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wC3)) (.f64 wC2)))
    (.f64 wNH)))
    (.add64 (v# 6) (.add64 (.mul64 (v# 4) (v# 9)) (.add64 (.mul64 (v# 4) (.add64 (v# 8) (v# 1)))
      (.add64 (.mul64 (v# 3) (v# 9)) (.add64 (.mul64 (v# 6) (v# 0)) (v# 5)))))))))))))

theorem d2nKerIR_eval (ws : List (BitVec 64)) : D1KerIR (d2nKerIR ws) (d2nKer ws) := by
  intro Γ i rh rl ρ
  simp only [d2nKerIR, Exp.evalP, Env.get, d2nKer, d2nKS]

end Mathri.Sin
