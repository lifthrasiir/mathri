/-
The even and odd parts of the kernel of `cosh_p2` and `sinh_p2` without FMA
(`Mathri.Sinh.h2nKerF`):

    w = z·z,  e2 = w·(w·C4 + C2),  o = (z·w)·(w·C5 + C3) + z
    pp = e2 + o,  pm = e2 - o

with `C2 = 1/2` and `C3`, `C4`, `C5` within `2^-50` of `1/6`, `1/24`, `1/120`. For `|z| ≤ 0.0013541`
within `2^-63 + 2^-72` of `zt` (the FMA-free reduction, `Mathri.Exp.efP1n_red`), `pp` is within
`2^-60` of `e^zt - 1` and `pm` of `e^-zt - 1` (`h2nPm_spec`), as with FMA
(`Mathri.Sinh.h2Pm_spec`):

* the roundings (`h2nPm_real`): those of the FMA kernel, and three products rounded before their
  sums (`Mathri.Sinh.h2nMadd`), each below `2^-81` as the products are small: `2^-61` in all;
* Taylor's polynomial of degree 5, with the coefficients' `2^-50`: `2^-66` (`h2nPm_approx`);
* `e^z` against `e^zt`: `2^-62` (`h2nPm_near`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Sinh.F64.P2.NoFma.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- One rounding with an extra error `X` of an exact value bounded by `M`. -/
private theorem h2nStep {r e M X : ℝ} (h : |r - e| ≤ 1 / 9007199254740992 * |e| + X)
    (hM : |e| ≤ M) : |r - e| ≤ M / 9007199254740992 + X ∧ |r| ≤ M + (M / 9007199254740992 + X) := by
  have h1 : |r - e| ≤ M / 9007199254740992 + X := by
    have := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [h, this]
  refine ⟨h1, ?_⟩
  have := abs_le_of_sub h1; linarith only [this, hM]

set_option maxHeartbeats 1000000 in
/-- The roundings, on real numbers: each hypothesis is one operation, `c`, `m` and `o` a product
and a sum. -/
private theorem h2nPm_real {z c3 c4 c5 w c e2 m zw o yp yn : ℝ} (hz : |z| ≤ 13541 / 10 ^ 7)
    (h3 : |c3| ≤ 16667 / 100000) (h4 : |c4| ≤ 1 / 20) (h5 : |c5| ≤ 1 / 100)
    (ew : |w - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (ec : |c - (w * c4 + 1 / 2)| ≤ 1 / 9007199254740992 * |w * c4 + 1 / 2| +
      (1 / 2 ^ 52 * |w * c4| + 1 / 2 ^ 198))
    (ee : |e2 - w * c| ≤ 1 / 9007199254740992 * |w * c| + 1 / 2 ^ 200)
    (em : |m - (w * c5 + c3)| ≤ 1 / 9007199254740992 * |w * c5 + c3| +
      (1 / 2 ^ 52 * |w * c5| + 1 / 2 ^ 198))
    (ezw : |zw - z * w| ≤ 1 / 9007199254740992 * |z * w| + 1 / 2 ^ 200)
    (eo : |o - (zw * m + z)| ≤ 1 / 9007199254740992 * |zw * m + z| +
      (1 / 2 ^ 52 * |zw * m| + 1 / 2 ^ 198))
    (ep : |yp - (e2 + o)| ≤ 1 / 9007199254740992 * |e2 + o| + 1 / 2 ^ 200)
    (en : |yn - (e2 - o)| ≤ 1 / 9007199254740992 * |e2 - o| + 1 / 2 ^ 200) :
    |yp - (z + z ^ 2 / 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5)| ≤ 1 / 2 ^ 61 ∧
      |yn - (-z + (-z) ^ 2 / 2 + c3 * (-z) ^ 3 + c4 * (-z) ^ 4 + c5 * (-z) ^ 5)| ≤ 1 / 2 ^ 61 ∧
      |yp| ≤ 13552 / 10 ^ 7 ∧ |yn| ≤ 13552 / 10 ^ 7 := by
  -- w
  have hzz : |z * z| ≤ 13541 / 10 ^ 7 * (13541 / 10 ^ 7) := pm hz hz
  obtain ⟨ew', hw⟩ := h2nStep ew hzz
  have hw' : |w| ≤ 1834 / 10 ^ 9 := by linarith only [hw]
  -- c
  have hC : |w * c4 + 1 / 2| ≤ 1834 / 10 ^ 9 * (1 / 20) + 1 / 2 :=
    (abs_add_le _ _).trans (add_le_add (pm hw' h4) (by norm_num))
  have ec2 : |c - (w * c4 + 1 / 2)| ≤ 1 / 9007199254740992 * |w * c4 + 1 / 2| +
      (1 / 2 ^ 52 * (1834 / 10 ^ 9 * (1 / 20)) + 1 / 2 ^ 198) := by
    have := pm hw' h4; linarith only [ec, this]
  obtain ⟨ec', hc⟩ := h2nStep ec2 hC
  have hc' : |c| ≤ 5000001 / 10 ^ 7 := by linarith only [hc]
  -- e2
  obtain ⟨ee', -⟩ := h2nStep ee (pm hw' hc')
  -- m
  have hM : |w * c5 + c3| ≤ 1834 / 10 ^ 9 * (1 / 100) + 16667 / 100000 :=
    (abs_add_le _ _).trans (add_le_add (pm hw' h5) h3)
  have em2 : |m - (w * c5 + c3)| ≤ 1 / 9007199254740992 * |w * c5 + c3| +
      (1 / 2 ^ 52 * (1834 / 10 ^ 9 * (1 / 100)) + 1 / 2 ^ 198) := by
    have := pm hw' h5; linarith only [em, this]
  obtain ⟨em', hm⟩ := h2nStep em2 hM
  have hm' : |m| ≤ 16668 / 100000 := by linarith only [hm]
  -- zw
  obtain ⟨ezw', hzw⟩ := h2nStep ezw (pm hz hw')
  have hzw' : |zw| ≤ 24836 / 10 ^ 13 := by linarith only [hzw]
  -- o
  have hO : |zw * m + z| ≤ 24836 / 10 ^ 13 * (16668 / 100000) + 13541 / 10 ^ 7 :=
    (abs_add_le _ _).trans (add_le_add (pm hzw' hm') hz)
  have eo2 : |o - (zw * m + z)| ≤ 1 / 9007199254740992 * |zw * m + z| +
      (1 / 2 ^ 52 * (24836 / 10 ^ 13 * (16668 / 100000)) + 1 / 2 ^ 198) := by
    have := pm hzw' hm'; linarith only [eo, this]
  obtain ⟨eo', -⟩ := h2nStep eo2 hO
  -- e2 against z²/2 + c4·z⁴
  have hE : |e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))| ≤ 3 / 10 ^ 21 := by
    have e : e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z)) = (e2 - w * c) + (w - z * z) * c +
        z * z * (c - (w * c4 + 1 / 2)) + z * z * c4 * (w - z * z) := by ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    have t1 := pm ew' hc'
    have t2 := pm hzz ec'
    have t3 := pm (pm hzz h4) ew'
    norm_num at ee' t1 t2 t3 ⊢
    linarith only [ee', t1, t2, t3]
  have hE2 : |z * z * (1 / 2) + c4 * (z * z) * (z * z)| ≤ 918 / 10 ^ 9 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have q1 : |z * z| * |(1 / 2 : ℝ)| ≤ 13541 / 10 ^ 7 * (13541 / 10 ^ 7) * (1 / 2) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_right hzz (by norm_num)
    have q2 : |c4| * |z * z| * |z * z| ≤ 1 / 20 * (13541 / 10 ^ 7 * (13541 / 10 ^ 7)) *
        (13541 / 10 ^ 7 * (13541 / 10 ^ 7)) :=
      mul_le_mul (mul_le_mul h4 hzz (abs_nonneg _) (by norm_num)) hzz (abs_nonneg _) (by positivity)
    norm_num at q1 q2 ⊢
    linarith only [q1, q2]
  -- o against z + c3·z³ + c5·z⁵
  have hOd : |o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z)| ≤ 1504 / 10 ^ 22 := by
    have e : o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z) = (o - (zw * m + z)) +
        (zw - z * w) * m + z * w * (m - (w * c5 + c3)) +
        z * (w - z * z) * (c3 + c5 * (w + z * z)) := by ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    have t1 := pm ezw' hm'
    have t2 := pm (pm hz hw') em'
    have hS : |c3 + c5 * (w + z * z)| ≤ 16667 / 100000 + 1 / 100 * (1834 / 10 ^ 9 + 13541 / 10 ^ 7 *
        (13541 / 10 ^ 7)) :=
      (abs_add_le _ _).trans (add_le_add h3 (pm h5 ((abs_add_le _ _).trans (add_le_add hw' hzz))))
    have t3 := pm (pm hz ew') hS
    norm_num at eo' t1 t2 t3 ⊢
    linarith only [eo', t1, t2, t3]
  have hOz : |z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z| ≤ 135411 / 10 ^ 8 := by
    have q1 : |c3 * (z * z) * z| ≤ 5 / 10 ^ 10 := (pm (pm h3 hzz) hz).trans (by norm_num)
    have q2 : |c5 * (z * z) * (z * z) * z| ≤ 1 / 10 ^ 14 :=
      (pm (pm (pm h5 hzz) hzz) hz).trans (by norm_num)
    have r1 := abs_add_le (z + c3 * (z * z) * z) (c5 * (z * z) * (z * z) * z)
    have r2 := abs_add_le z (c3 * (z * z) * z)
    have : (13541 / 10 ^ 7 : ℝ) + 5 / 10 ^ 10 + 1 / 10 ^ 14 ≤ 135411 / 10 ^ 8 := by norm_num
    linarith only [q1, q2, hz, r1, r2, this]
  -- the sums
  have hS : (3 / 10 ^ 21 : ℝ) + 918 / 10 ^ 9 + 1504 / 10 ^ 22 + 135411 / 10 ^ 8 ≤ 13551 / 10 ^ 7 := by
    norm_num
  have hP : |e2 + o| ≤ 13551 / 10 ^ 7 := by
    have e : e2 + o = (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))) +
        (z * z * (1 / 2) + c4 * (z * z) * (z * z)) +
        (o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z)) +
        (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z) := by ring
    rw [e]; refine (abs_add4 _ _ _ _).trans ?_
    linarith only [hE, hE2, hOd, hOz, hS]
  have hN : |e2 - o| ≤ 13551 / 10 ^ 7 := by
    have e : e2 - o = (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))) +
        (z * z * (1 / 2) + c4 * (z * z) * (z * z)) +
        -(o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z)) +
        -(z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z) := by ring
    rw [e]; refine (abs_add4 _ _ _ _).trans ?_
    rw [abs_neg, abs_neg]
    linarith only [hE, hE2, hOd, hOz, hS]
  obtain ⟨ep', hp⟩ := h2nStep ep hP
  obtain ⟨en', hn⟩ := h2nStep en hN
  have hT : (13551 / 10 ^ 7 : ℝ) / 9007199254740992 + 1 / 2 ^ 200 + 3 / 10 ^ 21 + 1504 / 10 ^ 22 ≤
      1 / 2 ^ 61 := by norm_num
  have hB : (13551 / 10 ^ 7 : ℝ) + (13551 / 10 ^ 7 / 9007199254740992 + 1 / 2 ^ 200) ≤
      13552 / 10 ^ 7 := by norm_num
  refine ⟨?_, ?_, by linarith only [hp, hB], by linarith only [hn, hB]⟩
  · have e : yp - (z + z ^ 2 / 2 + c3 * z ^ 3 + c4 * z ^ 4 + c5 * z ^ 5) = (yp - (e2 + o)) +
        (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))) +
        (o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z)) := by ring
    rw [e]
    have r1 := abs_add_le (yp - (e2 + o) + (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))))
      (o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z))
    have r2 := abs_add_le (yp - (e2 + o)) (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z)))
    linarith only [r1, r2, ep', hE, hOd, hT]
  · have e : yn - (-z + (-z) ^ 2 / 2 + c3 * (-z) ^ 3 + c4 * (-z) ^ 4 + c5 * (-z) ^ 5) =
        (yn - (e2 - o)) + (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))) +
        -(o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z)) := by ring
    rw [e]
    have r1 := abs_add_le (yn - (e2 - o) + (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z))))
      (-(o - (z + c3 * (z * z) * z + c5 * (z * z) * (z * z) * z)))
    have r2 := abs_add_le (yn - (e2 - o)) (e2 - (z * z * (1 / 2) + c4 * (z * z) * (z * z)))
    rw [abs_neg] at r1
    linarith only [r1, r2, en', hE, hOd, hT]

/-- Taylor's polynomial of degree 5 with the coefficients `c3`, `c4`, `c5`. -/
private theorem h2nPm_approx {t c3 c4 c5 : ℝ} (ht : |t| ≤ 13541 / 10 ^ 7)
    (h3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50) (h4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50)
    (h5 : |c5 - 1 / 120| ≤ 1 / 2 ^ 50) :
    |t + t ^ 2 / 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 - (Real.exp t - 1)| ≤ 1 / 2 ^ 66 := by
  have hT := Mathri.Real.exp_taylor5 (t := t) (ht.trans (by norm_num))
  have p3 : |t| ^ 3 ≤ (13541 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ht 3
  have p4 : |t| ^ 4 ≤ (13541 / 10 ^ 7) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ht 4
  have p5 : |t| ^ 5 ≤ (13541 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) ht 5
  have p6 : |t| ^ 6 ≤ (13541 / 10 ^ 7) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) ht 6
  have t3 : |t ^ 3 * (c3 - 1 / 6)| ≤ (13541 / 10 ^ 7) ^ 3 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p3 h3 (abs_nonneg _) (by positivity)
  have t4 : |t ^ 4 * (c4 - 1 / 24)| ≤ (13541 / 10 ^ 7) ^ 4 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p4 h4 (abs_nonneg _) (by positivity)
  have t5 : |t ^ 5 * (c5 - 1 / 120)| ≤ (13541 / 10 ^ 7) ^ 5 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p5 h5 (abs_nonneg _) (by positivity)
  have t6 : |t| ^ 6 * (7 / 4320) ≤ (13541 / 10 ^ 7) ^ 6 * (7 / 4320) := by linarith only [p6]
  have e : t + t ^ 2 / 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5 - (Real.exp t - 1) =
      t ^ 3 * (c3 - 1 / 6) + t ^ 4 * (c4 - 1 / 24) + t ^ 5 * (c5 - 1 / 120) -
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by ring
  rw [e]
  have a1 := abs_sub (t ^ 3 * (c3 - 1 / 6) + t ^ 4 * (c4 - 1 / 24) + t ^ 5 * (c5 - 1 / 120))
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a2 := abs_add_le (t ^ 3 * (c3 - 1 / 6) + t ^ 4 * (c4 - 1 / 24)) (t ^ 5 * (c5 - 1 / 120))
  have a3 := abs_add_le (t ^ 3 * (c3 - 1 / 6)) (t ^ 4 * (c4 - 1 / 24))
  have hn : (13541 / 10 ^ 7 : ℝ) ^ 3 * (1 / 2 ^ 50) + (13541 / 10 ^ 7) ^ 4 * (1 / 2 ^ 50) +
      (13541 / 10 ^ 7) ^ 5 * (1 / 2 ^ 50) + (13541 / 10 ^ 7) ^ 6 * (7 / 4320) ≤ 1 / 2 ^ 66 := by
    norm_num
  linarith only [a1, a2, a3, t3, t4, t5, t6, hT, hn]

/-- `e^z` against `e^zt` for `z` within `2^-63 + 2^-72` of a small `zt`. -/
private theorem h2nPm_near {z zt : ℝ} (hzt : |zt| ≤ 13540 / 10 ^ 7)
    (hd : |z - zt| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 72) : |Real.exp z - Real.exp zt| ≤ 1 / 2 ^ 62 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := zt) (hzt.trans (by norm_num))
  have hzt2 : zt ^ 2 ≤ (13540 / 10 ^ 7) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzt 2
  have hE : Real.exp zt ≤ 10014 / 10000 := by
    have := (abs_le.1 h1).2
    have := (abs_le.1 hzt).2
    have : (1 : ℝ) + 13540 / 10 ^ 7 + (13540 / 10 ^ 7) ^ 2 ≤ 10014 / 10000 := by norm_num
    linarith
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := z - zt) (hd.trans (by norm_num))
  have hd2 : (z - zt) ^ 2 ≤ (1 / 2 ^ 63 + 1 / 2 ^ 72) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h3 : |Real.exp (z - zt) - 1| ≤ (1 / 2 ^ 63 + 1 / 2 ^ 72) + (1 / 2 ^ 63 + 1 / 2 ^ 72) ^ 2 := by
    have e : Real.exp (z - zt) - 1 = (Real.exp (z - zt) - 1 - (z - zt)) + (z - zt) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [h2, hd2, hd]
  have e : Real.exp z - Real.exp zt = Real.exp zt * (Real.exp (z - zt) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul hE h3 (abs_nonneg _) (by norm_num)
  have hn : (10014 / 10000 : ℝ) * ((1 / 2 ^ 63 + 1 / 2 ^ 72) + (1 / 2 ^ 63 + 1 / 2 ^ 72) ^ 2) ≤
      1 / 2 ^ 62 := by norm_num
  linarith only [this, hn]

set_option maxHeartbeats 1000000 in
/-- **The even and odd parts** without FMA: `pp` within `2^-60` of `e^zt - 1`, `pm` of
`e^-zt - 1`. -/
theorem h2nPm_spec {C2 C3 C4 C5 z : Binary64} {zt : ℝ} (f2 : Fin64 C2) (v2 : val C2 = 1 / 2)
    (f3 : Fin64 C3) (h3 : |val C3 - 1 / 6| ≤ 1 / 2 ^ 50) (f4 : Fin64 C4)
    (h4 : |val C4 - 1 / 24| ≤ 1 / 2 ^ 50) (f5 : Fin64 C5) (h5 : |val C5 - 1 / 120| ≤ 1 / 2 ^ 50)
    (fz : Fin64 z) (hz : |val z| ≤ 13541 / 10 ^ 7) (hzt : |zt| ≤ 13540 / 10 ^ 7)
    (hd : |val z - zt| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 72) :
    let w := z * z
    let e2 := w * (w * C4 + C2)
    let o := (z * w) * (w * C5 + C3) + z
    Fin64 (e2 + o) ∧ Fin64 (e2 - o) ∧
      |val (e2 + o) - (Real.exp zt - 1)| ≤ 1 / 2 ^ 60 ∧
      |val (e2 - o) - (Real.exp (-zt) - 1)| ≤ 1 / 2 ^ 60 ∧
      |val (e2 + o)| ≤ 1 / 700 ∧ |val (e2 - o)| ≤ 1 / 700 := by
  intro w e2 o
  have a3 : |val C3| ≤ 16667 / 100000 := by
    have := abs_le_of_sub h3; norm_num at this ⊢; linarith only [this]
  have a4 : |val C4| ≤ 1 / 20 := by
    have := abs_le_of_sub h4; norm_num at this ⊢; linarith only [this]
  have a5 : |val C5| ≤ 1 / 100 := by
    have := abs_le_of_sub h5; norm_num at this ⊢; linarith only [this]
  have b2 : |val C2| ≤ 1 / 2 := by rw [v2]; norm_num
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨gw, ew, -⟩ := rn_mul fz fz hz1 hz1 (by norm_num)
  have aw : |val w| ≤ 1834 / 10 ^ 9 := by
    have k1 := abs_le_of_sub (weaken_η ew)
    have k2 : |val z * val z| ≤ 13541 / 10 ^ 7 * (13541 / 10 ^ 7) := pm hz hz
    linarith only [k1, k2]
  obtain ⟨gc, ec, ac⟩ := h2nMadd gw f4 f2 aw a4 b2 (by norm_num)
  obtain ⟨ge, ee, ae⟩ := rn_mul gw gc aw ac (by norm_num)
  obtain ⟨gm, em, -⟩ := h2nMadd gw f5 f3 aw a5 a3 (by norm_num)
  have am : |val (w * C5 + C3)| ≤ 16668 / 100000 := by
    have k1 := abs_le_of_sub em
    have k2 : |val w * val C5 + val C3| ≤ 1834 / 10 ^ 9 * (1 / 100) + 16667 / 100000 :=
      (abs_add_le _ _).trans (add_le_add (pm aw a5) a3)
    have k3 := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    have k4 := pm aw a5
    linarith only [k1, k2, k3, k4]
  obtain ⟨gzw, ezw, -⟩ := rn_mul fz gw hz aw (by norm_num)
  have azw : |val (z * w)| ≤ 24836 / 10 ^ 13 := by
    have k1 := abs_le_of_sub (weaken_η ezw)
    have k2 : |val z * val w| ≤ 13541 / 10 ^ 7 * (1834 / 10 ^ 9) := pm hz aw
    linarith only [k1, k2]
  obtain ⟨go, eo, ao⟩ := h2nMadd gzw gm fz azw am hz (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_add ge go ae ao (by norm_num)
  obtain ⟨gn, en, -⟩ := rn_sub ge go ae ao (by norm_num)
  rw [v2] at ec
  obtain ⟨r1, r2, hp, hn⟩ := h2nPm_real hz a3 a4 a5 (weaken_η ew) ec (weaken_η ee)
    em (weaken_η ezw) eo (weaken_η ep) (weaken_η en)
  have hzt' : |-zt| ≤ 13540 / 10 ^ 7 := by rwa [abs_neg]
  have hd' : |-val z - -zt| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 72 := by
    rw [show -val z - -zt = -(val z - zt) by ring, abs_neg]; exact hd
  have hz' : |-val z| ≤ 13541 / 10 ^ 7 := by rwa [abs_neg]
  have q1 := h2nPm_approx hz h3 h4 h5
  have q2 := h2nPm_approx hz' h3 h4 h5
  have n1 := h2nPm_near hzt hd
  have n2 := h2nPm_near hzt' hd'
  refine ⟨gp, gn, ?_, ?_, ?_, ?_⟩
  · have e : val (e2 + o) - (Real.exp zt - 1) =
        (val (e2 + o) - (val z + val z ^ 2 / 2 + val C3 * val z ^ 3 + val C4 * val z ^ 4 +
          val C5 * val z ^ 5)) +
        (val z + val z ^ 2 / 2 + val C3 * val z ^ 3 + val C4 * val z ^ 4 + val C5 * val z ^ 5 -
          (Real.exp (val z) - 1)) + (Real.exp (val z) - Real.exp zt) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    norm_num at r1 q1 n1 ⊢; linarith only [r1, q1, n1]
  · have e : val (e2 - o) - (Real.exp (-zt) - 1) =
        (val (e2 - o) - (-val z + (-val z) ^ 2 / 2 + val C3 * (-val z) ^ 3 +
          val C4 * (-val z) ^ 4 + val C5 * (-val z) ^ 5)) +
        (-val z + (-val z) ^ 2 / 2 + val C3 * (-val z) ^ 3 + val C4 * (-val z) ^ 4 +
          val C5 * (-val z) ^ 5 - (Real.exp (-val z) - 1)) +
        (Real.exp (-val z) - Real.exp (-zt)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    norm_num at r2 q2 n2 ⊢; linarith only [r2, q2, n2]
  · exact hp.trans (by norm_num)
  · exact hn.trans (by norm_num)

end Mathri.Sinh
