/-
The error of `Mathri.Special.Logistic.F32.expFn` in every rounding mode (`expFn_relM`): within
`15/4·u` of `e^x`, relatively (`u = 2^-53`), for `|x| ≤ 690`, with FMA and without. The reduction by
`log 2/512` takes `n` within `1` of `x·512/log 2`, so the reduced argument `v` is at most a whole
step; `q` is within `1.1u` of `e^v - 1 + tr` (`poly_real`), and the last operation adds `2u`.
-/
module

public import Mathri.Special.Logistic.F32.ExpModePoly
public import Mathri.Special.Logistic.F64.Err
public import Mathri.Exp2.F64.AnyMode.Deg4
import Mathri.Exp.F64.AnyMode.NoFma.KerRed
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Exp2.F64.CR.QuickTable
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.Real.Exp2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic.F32

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.Exp2.Deg4 Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The reduction without FMA. -/
private theorem redN (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 690) :
    ∃ n : ℤ, -518400 ≤ n ∧ n ≤ 518400 ∧
      (ExecFloat.Binary.toNatBits (expSn m x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      Fin64 (expZn m x) ∧ |val (expZn m x) - (val x - n * (Real.log 2 / 512))| ≤ 7 / 10 ^ 18 ∧
      |val x - n * (Real.log 2 / 512)| ≤ 137 / 100000 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  norm_num at l1 l2
  have hi := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
  have hh := of_decodes (w := wPnL2H) (q := 372130559 / 274877906944) (by decide +kernel)
  have hl := of_decodes (w := wPnL2L) (q := -3250300606318355 / 39614081257132168796771975168)
    (by decide +kernel)
  push_cast at hi hh hl
  have hC : |(3248660424278399 / 4398046511104 : ℝ)| = 3248660424278399 / 4398046511104 :=
    abs_of_pos (by norm_num)
  have hXC : |val x * (3248660424278399 / 4398046511104)| ≤ 510000 := by
    rw [abs_mul, hC]
    have := mul_le_mul_of_nonneg_right hxa (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 4398046511104)
    exact this.trans (by norm_num)
  obtain ⟨n, na, np, fk, vk, hmod⟩ := Mathri.Exp.mulSH_spec m (x := x) (w := wQInv)
    (C := 3248660424278399 / 4398046511104) hx hi.1 hi.2 (hXC.trans (by norm_num))
  change Fin64 (expKn m x) at fk
  change val (expKn m x) = n at vk
  change (ExecFloat.Binary.toNatBits (expSn m x) : ℤ) % 4503599627370496 = _ at hmod
  have hnb : |(n : ℝ)| ≤ 518400 := by
    have := abs_le_of_sub np
    linarith only [this, hXC, (by norm_num : (1 : ℝ) / 2 ^ 29 ≤ 1)]
  obtain ⟨n1, n2⟩ := abs_le.1 hnb
  set L := Real.log 2 / 512 with hL
  have hL0 : 0 < L := by rw [hL]; linarith only [l1]
  have hL1 : L ≤ 13539 / 10000000 := by rw [hL]; linarith only [l2]
  have hCL : |val x * (3248660424278399 / 4398046511104) * L - val x| ≤ 1 / 10 ^ 8 := by
    rw [show val x * (3248660424278399 / 4398046511104) * L - val x =
      val x * (3248660424278399 / 4398046511104 * L - 1) by ring, abs_mul]
    have h : |3248660424278399 / 4398046511104 * L - 1| ≤ 1 / 10 ^ 12 := by
      rw [hL, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
    exact (mul_le_mul hxa h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hv : |val x - n * L| ≤ 137 / 100000 := by
    have e : val x - n * L = -((n - val x * (3248660424278399 / 4398046511104)) * L) -
        (val x * (3248660424278399 / 4398046511104) * L - val x) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hL0]
    have := mul_le_mul np hL1 hL0.le (by norm_num)
    linarith only [this, hCL,
      (by norm_num : (1 + 1 / 2 ^ 29) * (13539 / 10000000) + 1 / 10 ^ 8 ≤ (137 : ℝ) / 100000)]
  have hHL : |(372130559 / 274877906944 : ℝ) + -3250300606318355 / 39614081257132168796771975168 - L|
      ≤ 1 / 10 ^ 29 := by
    rw [hL, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
  -- `k·H`, exact
  have hg : OnGrid ((n : ℝ) * (372130559 / 274877906944)) := by
    have nz : |n| ≤ 518400 := by rw [← Int.cast_abs] at hnb; exact_mod_cast hnb
    refine ⟨n * 372130559, -38, by push_cast; norm_num; ring, ?_, by norm_num⟩
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right nz (abs_nonneg _)) (by norm_num)
  have hnH : |(n : ℝ) * (372130559 / 274877906944)| ≤ 1000 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hnb (abs_nonneg _)).trans ?_
    norm_num [abs_of_pos]
  obtain ⟨f1, v1⟩ := mulM_exact m fk hh.1 (by
    rw [vk, hh.2]; exact hnH.trans (by norm_num)) (by rw [vk, hh.2]; exact hg)
  rw [vk, hh.2] at v1
  have nL : |(n : ℝ) * (-3250300606318355 / 39614081257132168796771975168)| ≤ 1 / 10 ^ 7 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hnb (abs_nonneg _)).trans ?_
    norm_num [abs_of_pos]
  obtain ⟨f2, e2, -⟩ := rm_mul m fk hl.1 (A := 518400) (B := 1) (by rw [vk]; exact hnb)
    (by rw [hl.2]; norm_num [abs_le]) (by norm_num)
  rw [vk, hl.2] at e2
  have s2 := (small_err e2 (nL.trans (by norm_num))).1
  have hnHL : |val x - n * (372130559 / 274877906944)| ≤ 1 / 500 := by
    have e : val x - n * (372130559 / 274877906944) = (val x - n * L) -
        n * ((372130559 / 274877906944 : ℝ) + -3250300606318355 / 39614081257132168796771975168 - L) +
        n * (-3250300606318355 / 39614081257132168796771975168) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_mul (n : ℝ) (_ - L)]
    have := mul_le_mul hnb hHL (abs_nonneg _) (by norm_num)
    linarith only [this, hv, nL,
      (by norm_num : (137 : ℝ) / 100000 + 518400 * (1 / 10 ^ 29) + 1 / 10 ^ 7 ≤ 1 / 500)]
  have xb : |val x| ≤ 690 := hxa
  obtain ⟨f3, v3⟩ := subM_spec m hx f1 (by
    rw [v1]; refine (abs_sub _ _).trans ?_
    exact (add_le_add xb hnH).trans (by norm_num))
  have e3 := roundAtM_err m (val x - val (ExecFloat.Binary.mul (expKn m x) (d64 wPnL2H) m))
  rw [← v3, v1] at e3
  have s3 := small_err e3 (hnHL.trans (by norm_num))
  set a := ExecFloat.Binary.sub x (ExecFloat.Binary.mul (expKn m x) (d64 wPnL2H) m) m
  set b := ExecFloat.Binary.mul (expKn m x) (d64 wPnL2L) m
  have hb : |val b| ≤ 2 / 10 ^ 7 := by
    have := abs_le_of_sub s2
    linarith only [this, nL, (by norm_num : (1 : ℝ) / 10 ^ 17 * (23 / 100) ≤ 1 / 10 ^ 7)]
  have ha : |val a| ≤ 3 / 1000 := by
    linarith only [s3.2, hnHL, (by norm_num : (1 : ℝ) / 500 + 1 / 10 ^ 17 ≤ 3 / 1000)]
  obtain ⟨f4, v4⟩ := subM_spec m f3 f2 (by
    refine (abs_sub _ _).trans ?_
    exact (add_le_add ha hb).trans (by norm_num))
  have e4 := roundAtM_err m (val a - val b)
  rw [← v4] at e4
  have ab : |val a - val b| ≤ 1 / 100 := by
    refine (abs_sub _ _).trans ?_
    exact (add_le_add ha hb).trans (by norm_num)
  have s4 := (small_err e4 ab).1
  have nz : |n| ≤ 518400 := by rw [← Int.cast_abs] at hnb; exact_mod_cast hnb
  obtain ⟨m1, m2⟩ := abs_le.1 nz
  refine ⟨n, m1, m2, hmod, f4, ?_, hv⟩
  change |val (ExecFloat.Binary.sub a b m) - _| ≤ _
  have e : val (ExecFloat.Binary.sub a b m) - (val x - n * L) =
      (val (ExecFloat.Binary.sub a b m) - (val a - val b)) +
      (val a - (val x - n * (372130559 / 274877906944))) -
      (val b - n * (-3250300606318355 / 39614081257132168796771975168)) -
      n * ((372130559 / 274877906944 : ℝ) + -3250300606318355 / 39614081257132168796771975168 - L) := by
    ring
  rw [e]
  have i := mul_le_mul hnb hHL (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at i
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  linarith only [s4, s3.1, s2, i, (by norm_num : (1 : ℝ) / 10 ^ 17 * (23 / 100) +
    1 / 10 ^ 17 * (23 / 100) + 1 / 10 ^ 17 * (23 / 100) + 518400 * (1 / 10 ^ 29) ≤ 7 / 10 ^ 18)]

/-- `t·(1 + q)` against `e^x`. -/
private theorem exact_real {h r q v T P : ℝ} (h1 : 1 ≤ h) (hP : 0 < P) (hv : |v| ≤ 137 / 100000)
    (hr : |r| ≤ 1 / 2 ^ 53) (hT : |h * (1 + r) - T| ≤ h * (1 + r) / 2 ^ 74)
    (hq : |q - (Real.exp v - 1 + r)| ≤ 13 / 10 ^ 17) :
    |h * P * (1 + q) - T * P * Real.exp v| ≤ 5 / 4 / 2 ^ 53 * (T * P * Real.exp v) := by
  have he := Real.abs_exp_sub_one_le (x := v) (hv.trans (by norm_num))
  have he1 : |Real.exp v - 1| ≤ 274 / 100000 := by linarith only [he, hv]
  obtain ⟨a1, a2⟩ := abs_le.1 he1
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have E0 : 99 / 100 ≤ Real.exp v := by linarith only [a1]
  set E := Real.exp v
  have h0 : 0 < h := by linarith only [h1]
  have hr1 : 999 / 1000 ≤ 1 + r := by
    linarith only [r1, (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1 / 1000)]
  have T0 : h * (997 / 1000) ≤ T := by
    obtain ⟨-, t2⟩ := abs_le.1 hT
    have k : h * (1 + r) * (998 / 999) ≤ T := by
      have : h * (1 + r) / 2 ^ 74 ≤ h * (1 + r) * (1 / 999) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg h0.le (le_trans (by norm_num) hr1))
      linarith only [this, t2]
    have := mul_le_mul_of_nonneg_left hr1 h0.le
    linarith only [k, this, h0]
  have T1 : |h * (1 + r) - T| ≤ h / 2 ^ 73 := by
    refine hT.trans ?_
    have e : h / 2 ^ 73 = h * 2 / 2 ^ 74 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [r2, (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1)]) h0.le) (by positivity)
  have main : |h * (1 + q) - T * E| ≤ h * (133 / 10 ^ 18) := by
    have e : h * (1 + q) - T * E = h * (q - (E - 1 + r)) - h * (r * (E - 1)) + (h * (1 + r) - T) * E := by
      ring
    rw [e]
    have i : |h * (q - (E - 1 + r))| ≤ h * (13 / 10 ^ 17) := by
      rw [abs_mul, abs_of_pos h0]; exact mul_le_mul_of_nonneg_left hq h0.le
    have j : |h * (r * (E - 1))| ≤ h * (1 / 2 ^ 53 * (274 / 100000)) := by
      rw [abs_mul, abs_mul, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr he1 (abs_nonneg _) (by positivity)) h0.le
    have k : |(h * (1 + r) - T) * E| ≤ h / 2 ^ 73 * 2 := by
      rw [abs_mul]
      exact mul_le_mul T1 (by rw [abs_of_pos (by linarith only [E0])]; linarith only [a2])
        (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    have s : (12 : ℝ) / 10 ^ 17 + 1 / 2 ^ 53 * (274 / 100000) + 2 / 2 ^ 73 ≤ 133 / 10 ^ 18 := by
      norm_num
    have := mul_le_mul_of_nonneg_left s h0.le
    linarith only [i, j, k, this]
  have TE : h * (98 / 100) ≤ T * E := by
    have := mul_le_mul T0 E0 (by norm_num) (le_trans (mul_nonneg h0.le (by norm_num)) T0)
    linarith only [this, h0]
  have fin : |h * (1 + q) - T * E| ≤ 5 / 4 / 2 ^ 53 * (T * E) := by
    refine main.trans ?_
    have s : (123 : ℝ) / 10 ^ 18 ≤ 5 / 4 / 2 ^ 53 * (98 / 100) := by norm_num
    have i := mul_le_mul_of_nonneg_left s h0.le
    have j := mul_le_mul_of_nonneg_left TE (by positivity : (0 : ℝ) ≤ 5 / 4 / 2 ^ 53)
    linarith only [i, j]
  have e : h * P * (1 + q) - T * P * E = (h * (1 + q) - T * E) * P := by ring
  rw [e, abs_mul, abs_of_pos hP]
  have := mul_le_mul_of_nonneg_right fin hP.le
  linarith only [this]

/-- `e^x = 2^(j/512)·2^k·e^(x - n·log 2/512)` for `n = 512k + j`. -/
private theorem exp_split {x L : ℝ} (hL : L = Real.log 2 / 512) {n k : ℤ} {j : ℕ}
    (hn : n = 512 * k + j) :
    Real.exp x = (2 : ℝ) ^ ((j : ℝ) / 512) * 2 ^ k * Real.exp (x - n * L) := by
  have hnr : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
  rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_eq, ← Real.exp_add]
  congr 1
  rw [hL, hnr]; ring

/-- The last operation, `fma(t, q, t)` or `t + t·q`, adds `2u` to `t·(1 + q)`. -/
private theorem last_ok (m : Mode) {t q : Binary64} (ft : Fin64 t) (fq : Fin64 q) {X : ℝ}
    (X0 : 0 < X) (Xl : 1 / 2 ^ 1000 ≤ X) (Xu : X ≤ 2 ^ 1000) (hq1 : |val q| ≤ 3 / 1000)
    (key : |val t * val q + val t - X| ≤ 5 / 4 / 2 ^ 53 * X) :
    (Fin64 (ExecFloat.Binary.fma t q t m) ∧
      |val (ExecFloat.Binary.fma t q t m) - X| ≤ 15 / 4 / 2 ^ 53 * X) ∧
    (Fin64 (ExecFloat.Binary.add t (ExecFloat.Binary.mul t q m) m) ∧
      |val (ExecFloat.Binary.add t (ExecFloat.Binary.mul t q m) m) - X| ≤ 15 / 4 / 2 ^ 53 * X) := by
  -- the sizes
  have big : (4 : ℝ) * 2 ^ 1000 ≤ 2 ^ (1023 : ℤ) := by rw [two_1023]; norm_num
  have tiny : (2 : ℝ) * η ≤ 1 / 2 ^ 60 * X := by
    have a : (2 : ℝ) * η ≤ 1 / 2 ^ 60 * (1 / 2 ^ 1000) := by
      rw [show (η : ℝ) = 1 / 2 ^ 1075 by norm_num [η]]; norm_num
    exact a.trans (mul_le_mul_of_nonneg_left Xl (by positivity))
  have E1 : |val t * val q + val t| ≤ (1 + 2 / 2 ^ 53) * X := by
    have := abs_le_of_sub key
    rw [abs_of_pos X0] at this
    have i := mul_le_mul_of_nonneg_right (show (5 : ℝ) / 4 / 2 ^ 53 ≤ 2 / 2 ^ 53 by norm_num) X0.le
    linarith only [this, i]
  have hu : (2 : ℝ) * u = 2 / 2 ^ 53 := by rw [show (u : ℝ) = 1 / 2 ^ 53 by norm_num [u]]; norm_num
  have Bb : (1 + 2 / 2 ^ 53) * X ≤ 2 * 2 ^ 1000 := mul_le_mul (by norm_num) Xu X0.le (by norm_num)
  refine ⟨?_, ?_⟩
  · obtain ⟨fy, vy⟩ := fmaM_val m ft fq ft ((E1.trans Bb).trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (by positivity)).trans big))
    refine ⟨fy, ?_⟩
    have ey := roundAtM_err m (val t * val q + val t)
    rw [← vy, hu] at ey
    have d1 := abs_sub_le (val (ExecFloat.Binary.fma t q t m)) (val t * val q + val t) X
    have i := mul_le_mul_of_nonneg_left E1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 53)
    have j := mul_le_mul_of_nonneg_right
      (show 2 / 2 ^ 53 * (1 + 2 / 2 ^ 53) + 1 / 2 ^ 60 + 5 / 4 / 2 ^ 53 ≤ (15 : ℝ) / 4 / 2 ^ 53 by
        norm_num) X0.le
    linarith only [d1, ey, key, i, j, tiny]
  · have ta : |val t| ≤ (1 + 1 / 100) * X := by
      have k1 : |val t * val q| ≤ |val t| * (3 / 1000) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
      have k2 := abs_sub_abs_le_abs_sub (val t) (-(val t * val q))
      rw [abs_neg, sub_neg_eq_add, add_comm] at k2
      have i := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) + 2 / 2 ^ 53 ≤ (1 + 1 / 100) * (1 - 3 / 1000) by norm_num) X0.le
      have : |val t| * (1 - 3 / 1000) ≤ (1 + 1 / 100) * X * (1 - 3 / 1000) := by
        linarith only [k1, k2, E1, i]
      exact le_of_mul_le_mul_right this (by norm_num)
    have tq2 : |val t * val q| ≤ 4 / 1000 * X := by
      rw [abs_mul]
      refine (mul_le_mul ta hq1 (abs_nonneg _) (mul_nonneg (by norm_num) X0.le)).trans ?_
      have := mul_le_mul_of_nonneg_right
        (show (1 + 1 / 100) * (3 / 1000) ≤ (4 : ℝ) / 1000 by norm_num) X0.le
      linarith only [this]
    have Xm : 4 / 1000 * X ≤ 2 ^ 1000 := mul_le_of_le_one_left X0.le (by norm_num) |>.trans Xu
    have big1 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) :=
      (le_mul_of_one_le_left (by positivity) (by norm_num)).trans big
    obtain ⟨fc, vc⟩ := mulM_spec m ft fq ((tq2.trans Xm).trans big1)
    have ec := roundAtM_err m (val t * val q)
    rw [← vc, hu] at ec
    set c := ExecFloat.Binary.mul t q m
    have ec' : |val c - val t * val q| ≤ 2 / 100 / 2 ^ 53 * X := by
      refine ec.trans ?_
      have i := mul_le_mul_of_nonneg_left tq2 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 53)
      have j := mul_le_mul_of_nonneg_right
        (show 2 / 2 ^ 53 * (4 / 1000) + 1 / 2 ^ 60 ≤ (2 : ℝ) / 100 / 2 ^ 53 by norm_num) X0.le
      linarith only [i, j, tiny]
    have S : |val t + val c| ≤ (1 + 3 / 2 ^ 53) * X := by
      have k1 := abs_sub_le (val t + val c) (val t * val q + val t) 0
      rw [sub_zero, sub_zero, show val t + val c - (val t * val q + val t) = val c - val t * val q by ring]
        at k1
      have i := mul_le_mul_of_nonneg_right
        (show 2 / 100 / 2 ^ 53 + (1 + 2 / 2 ^ 53) ≤ (1 : ℝ) + 3 / 2 ^ 53 by norm_num) X0.le
      linarith only [k1, ec', E1, i]
    have Sb : (1 + 3 / 2 ^ 53) * X ≤ 2 * 2 ^ 1000 :=
      mul_le_mul (by norm_num) Xu X0.le (by norm_num)
    obtain ⟨fy, vy⟩ := addM_spec m ft fc ((S.trans Sb).trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (by positivity)).trans big))
    refine ⟨fy, ?_⟩
    have ey := roundAtM_err m (val t + val c)
    rw [← vy, hu] at ey
    have d1 := abs_sub_le (val (ExecFloat.Binary.add t c m)) (val t + val c) X
    have d2 := abs_sub_le (val t + val c) (val t * val q + val t) X
    rw [show val t + val c - (val t * val q + val t) = val c - val t * val q by ring] at d2
    have i := mul_le_mul_of_nonneg_left S (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 53)
    have j := mul_le_mul_of_nonneg_right
      (show 2 / 2 ^ 53 * (1 + 3 / 2 ^ 53) + 1 / 2 ^ 60 + 2 / 100 / 2 ^ 53 + 5 / 4 / 2 ^ 53 ≤
        (15 : ℝ) / 4 / 2 ^ 53 by norm_num) X0.le
    linarith only [d1, d2, ey, ec', key, i, j, tiny]

/-- **`e^x` in every mode**: within `15/4·u`, relatively, for `|x| ≤ 690`. -/
theorem expFn_relM (f : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 690) :
    Fin64 ((expFn f).runM m x) ∧
      |val ((expFn f).runM m x) - Real.exp (val x)| ≤ 15 / 4 / 2 ^ 53 * Real.exp (val x) := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  norm_num at l1 l2
  set L := Real.log 2 / 512 with hL
  have hL0 : 0 < L := by rw [hL]; linarith only [l1]
  -- the reduction, the linear term and the polynomial
  have main : ∃ n : ℤ, -518400 ≤ n ∧ n ≤ 518400 ∧ ∃ s : Binary64, ∃ q : Binary64,
      s = (if f then sM m wQInv x else expSn m x) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      |val x - n * L| ≤ 137 / 100000 ∧ Fin64 q ∧
      |val q - (Real.exp (val x - n * L) - 1 +
        val (quickTrF Mathri.Exp2.F64.CR.QuickData.T512 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))))|
          ≤ 13 / 10 ^ 17 ∧
      q = (if f then qM m Mathri.Exp.F64.PnInst.W (zM m wQInv wQL2H x)
        (ExecFloat.Binary.add (ExecFloat.Binary.fma (-(kM m wQInv x)) (d64 wQL2L) (zM m wQInv wQL2H x) m)
          (quickTrF Mathri.Exp2.F64.CR.QuickData.T512 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))) m)
        else expQn m (expZn m x) (ExecFloat.Binary.add (expZn m x)
          (quickTrF Mathri.Exp2.F64.CR.QuickData.T512
            (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))) m)) := by
    obtain ⟨-, -, f3, e3, f4, e4⟩ := coefs
    -- the linear term `l` from `a ≈ v`, and the polynomial
    have lin : ∀ {a tr : Binary64} {v : ℝ}, Fin64 a → Fin64 tr → |val tr| ≤ 1 / 2 ^ 53 →
        |val a - v| ≤ 75 / 10 ^ 19 → |v| ≤ 137 / 100000 →
        Fin64 (ExecFloat.Binary.add a tr m) ∧
          |val (ExecFloat.Binary.add a tr m) - (v + val tr)| ≤ 1 / 10 ^ 17 ∧
          |val (ExecFloat.Binary.add a tr m)| ≤ 1 / 500 := by
      intro a tr v fa ftr htr ha hv
      have htr' : |val tr| ≤ 1 / 10 ^ 15 := htr.trans (by norm_num)
      have haa : |val a| ≤ 138 / 100000 := by
        have := abs_le_of_sub ha
        linarith only [this, hv, (by norm_num : (75 : ℝ) / 10 ^ 19 ≤ 1 / 100000)]
      obtain ⟨fl, el, -⟩ := rm_add m fa ftr haa htr' (by norm_num)
      have at' : |val a + val tr| ≤ 1 / 100 := by
        refine (abs_add_le _ _).trans ?_
        exact (add_le_add haa htr').trans (by norm_num)
      have s := (small_err el at').1
      have d : |val (ExecFloat.Binary.add a tr m) - (v + val tr)| ≤ 1 / 10 ^ 17 := by
        have t := abs_sub_le (val (ExecFloat.Binary.add a tr m)) (val a + val tr) (v + val tr)
        rw [add_sub_add_right_eq_sub] at t
        linarith only [t, s, ha,
          (by norm_num : (1 : ℝ) / 10 ^ 17 * (23 / 100) + 75 / 10 ^ 19 ≤ 1 / 10 ^ 17)]
      refine ⟨fl, d, ?_⟩
      have := abs_le_of_sub d
      have t := abs_add_le v (val tr)
      linarith only [this, t, hv, htr', (by norm_num : (137 : ℝ) / 100000 + 1 / 10 ^ 15 +
        1 / 10 ^ 17 ≤ 1 / 500)]
    have fin : ∀ {q l z : Binary64} {v r : ℝ}, Fin64 q → |val z - v| ≤ 3 / 10 ^ 14 →
        |v| ≤ 137 / 100000 → |val l - (v + r)| ≤ 1 / 10 ^ 17 →
        |val q - (val l + val z ^ 2 * (1 / 2 + val (d64 wQC3) * val z + val (d64 wQC4) * val z ^ 2))|
          ≤ 1 / 10 ^ 17 → |val q - (Real.exp v - 1 + r)| ≤ 13 / 10 ^ 17 := by
      intro q l z v r _ hz hv hl hq
      exact poly_real hv hz e3 e4 hq hl
    have zsmall : ∀ {z v : ℝ}, |z - v| ≤ 3 / 10 ^ 14 → |v| ≤ 137 / 100000 → |z| ≤ 1 / 500 := by
      intro z v hz hv
      have := abs_le_of_sub hz
      linarith only [this, hv, (by norm_num : (137 : ℝ) / 100000 + 3 / 10 ^ 14 ≤ 1 / 500)]
    cases f
    · obtain ⟨n, n1, n2, hmod, fz, ez, hv⟩ := redN m hx hxa
      rw [← hL] at ez hv
      have hnb : |(n : ℝ)| ≤ 518400 := by
        rw [← Int.cast_abs]; exact_mod_cast abs_le.2 ⟨n1, n2⟩
      obtain ⟨ftr, htr⟩ := pnTr_le Mathri.Exp2.F64.CR.QuickData.tabOK _ n hnb hmod
      set tr := quickTrF Mathri.Exp2.F64.CR.QuickData.T512
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (expSn m x))) with htrd
      have ez3 : |val (expZn m x) - (val x - n * L)| ≤ 3 / 10 ^ 14 := ez.trans (by norm_num)
      obtain ⟨fl, el, la⟩ := lin fz ftr htr (ez.trans (by norm_num)) hv
      obtain ⟨fq, eq⟩ := qN_ok m fz fl (zsmall ez3 hv) la
      exact ⟨n, n1, n2, expSn m x, _, rfl, hmod, hv, fq, fin fq ez3 hv el eq, rfl⟩
    · have hi := of_decodes (w := wQInv) (q := 3248660424278399 / 4398046511104) (by decide +kernel)
      have hh := of_decodes (w := wQL2H) (q := 6243314768165359 / 4611686018427387904) (by decide +kernel)
      have hl := of_decodes (w := wQL2L) (q := 7525737178955839 / 166153499473114484112975882535043072)
        (by decide +kernel)
      push_cast at hi hh hl
      obtain ⟨n, n1, n2, hnb, fk, vk, hmod, fz, ez1, ez2, hr⟩ := deg4_red m (Lam := L) hx hi.1 hi.2
        hh.1 hh.2 (by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3248660424278399 / 4398046511104)]
          have := mul_le_mul_of_nonneg_right hxa
            (by norm_num : (0 : ℝ) ≤ 3248660424278399 / 4398046511104)
          exact this.trans (by norm_num))
        hL0 (by rw [hL]; linarith only [l2]) (by
          rw [show val x * (3248660424278399 / 4398046511104) * L - val x =
            val x * (3248660424278399 / 4398046511104 * L - 1) by ring, abs_mul]
          have h : |3248660424278399 / 4398046511104 * L - 1| ≤ 1 / 10 ^ 12 := by
            rw [hL, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
          exact (mul_le_mul hxa h (abs_nonneg _) (by norm_num)).trans (by norm_num))
        (by rw [hL, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2])
      have hv : |val x - n * L| ≤ 137 / 100000 := by
        refine hr.trans ?_
        rw [hL]; norm_num at l2 ⊢; linarith only [l2]
      obtain ⟨ftr, htr⟩ := pnTr_le Mathri.Exp2.F64.CR.QuickData.tabOK _ n hnb hmod
      set tr := quickTrF Mathri.Exp2.F64.CR.QuickData.T512
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sM m wQInv x))) with htrd
      set z := zM m wQInv wQL2H x
      have vnk : val (-(kM m wQInv x)) = -n := by rw [val_neg fk, vk]
      have za : |val z| ≤ 1 / 500 := zsmall ez2 hv
      obtain ⟨fa, ea, -⟩ := rm_fma m (neg_fin fk) hl.1 fz (A := 518400) (B := 1)
        (by rw [vnk, abs_neg]; exact hnb) (by rw [hl.2]; norm_num [abs_le]) za (by norm_num)
      rw [vnk, hl.2] at ea
      have hHL : |(6243314768165359 / 4611686018427387904 : ℝ) +
          7525737178955839 / 166153499473114484112975882535043072 - L| ≤ 1 / 10 ^ 30 := by
        rw [hL, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2]
      have e1 : |val z + -(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) -
          (val x - n * L)| ≤ 2 / 10 ^ 18 := by
        have e : val z + -(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) -
            (val x - n * L) = (val z - (val x - n * (6243314768165359 / 4611686018427387904))) -
            n * ((6243314768165359 / 4611686018427387904 : ℝ) +
              7525737178955839 / 166153499473114484112975882535043072 - L) := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul (n : ℝ)]
        have := mul_le_mul hnb hHL (abs_nonneg _) (by norm_num)
        linarith only [ez1, this,
          (by norm_num : (1 : ℝ) / 10 ^ 18 + 518400 * (1 / 10 ^ 30) ≤ 2 / 10 ^ 18)]
      have arg : |-(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) + val z|
          ≤ 1 / 100 := by
        have := abs_le_of_sub e1
        rw [add_comm]
        linarith only [this, hv, (by norm_num : (137 : ℝ) / 100000 + 2 / 10 ^ 18 ≤ 1 / 100)]
      have s := (small_err ea arg).1
      set a := ExecFloat.Binary.fma (-(kM m wQInv x)) (d64 wQL2L) z m
      have ha : |val a - (val x - n * L)| ≤ 7 / 10 ^ 18 := by
        have t := abs_sub_le (val a)
          (-(n : ℝ) * (7525737178955839 / 166153499473114484112975882535043072) + val z) (val x - n * L)
        rw [add_comm] at e1
        linarith only [t, s, e1,
          (by norm_num : (1 : ℝ) / 10 ^ 17 * (23 / 100) + 2 / 10 ^ 18 ≤ 7 / 10 ^ 18)]
      obtain ⟨fl, el, la⟩ := lin fa ftr htr (ha.trans (by norm_num)) hv
      obtain ⟨fq, eq⟩ := qF_ok m fz fl za la
      exact ⟨n, n1, n2, sM m wQInv x, _, rfl, hmod, hv, fq, fin fq ez2 hv el eq, rfl⟩
  obtain ⟨n, n1, n2, s, q, hs, hmod, hv, fq, eq, hq⟩ := main
  -- the table
  obtain ⟨k, j, h, r, -, hn, hk1, hk2, ft, -, vt, vr, h1, h2, h3, h4⟩ :=
    quickT_specW Mathri.Exp2.F64.CR.QuickData.tabOK (ExecFloat.Binary.toNatBits s) n n1 n2 hmod
  rw [vr] at eq
  generalize htd : quickTF Mathri.Exp2.F64.CR.QuickData.T512
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) = t at ft vt
  have hp : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have eX := exp_split (x := val x) hL hn
  have key := exact_real h1 hp hv h3 h4 eq
  rw [← eX, ← vt] at key
  have X0 := Real.exp_pos (val x)
  have Xl : 1 / 2 ^ 1000 ≤ Real.exp (val x) := two_pow_le_exp (x := val x) 1000 (by
    have := (abs_le.1 hxa).1; norm_num; linarith only [this])
  have Xu : Real.exp (val x) ≤ 2 ^ 1000 := exp_le_two_pow' (x := val x) 1000 (by
    have := (abs_le.1 hxa).2; norm_num; linarith only [this])
  have tq : val t * (1 + val q) = val t * val q + val t := by ring
  rw [tq] at key
  have hq1 : |val q| ≤ 3 / 1000 := by
    have he := Real.abs_exp_sub_one_le (x := val x - n * L) (hv.trans (by norm_num))
    have := abs_le_of_sub eq
    have t := abs_add_le (Real.exp (val x - n * L) - 1) r
    linarith only [this, t, he, hv, h3, (by norm_num : (1 : ℝ) / 2 ^ 53 +
      13 / 10 ^ 17 ≤ 1 / 10000)]
  have last := last_ok m ft fq X0 Xl Xu hq1 key
  rw [expFn_runM]
  cases f
  · simp only [Bool.false_eq_true, ite_false] at hs hq
    have e : expM false m x = ExecFloat.Binary.add t (ExecFloat.Binary.mul t q m) m := by
      unfold expM
      simp only [Bool.false_eq_true, ite_false]
      rw [← htd, hq, hs]
    rw [e]
    exact last.2
  · simp only [ite_true] at hs hq
    have e : expM true m x = ExecFloat.Binary.fma t q t m := by
      unfold expM
      simp only [ite_true]
      rw [← htd, hq, hs]
    rw [e]
    exact last.1

/-- `expFn` is the `e^x` of `logistic` in every rounding mode. -/
theorem expFn_relW (f : Bool) (m : IR.Mode) : ExpRelW ((expFn f).runM m) 690 :=
  fun _ hy hb => expFn_relM f m hy hb

end Mathri.Special.Logistic.F32
