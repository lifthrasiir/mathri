/-
The series for `a ≤ 1`, `x ≤ 1`: `H(a, x)` from its polynomial at `x̂ = y + 3/4` and the step `x - x̂` with the slope `-(1 - a/2)` (`serH`).
-/
module

public import Mathri.Special.GammaIncInv.F64.TieA
public import Mathri.Special.GammaInc.F64.Data
public import Mathri.Special.GammaInc.SmallH
public import Mathri.Special.GammaInc.SmallAll
public import Mathri.Special.GammaInc.F64.Cert.Small
import Mathri.Special.GammaIncInv.F64.Cert.SerS
import all Mathri.Special.GammaInc.SmallBox
import all Mathri.Special.GammaInc.F64.Cert.Rows
import Mathri.Special.GammaInc.SmallArg
import Mathri.F64.EFT
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.Cheb Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

/-! ## The slope of `H` -/

/-- `2^89·(∂H/∂x + 1 - a/2)`. -/
def dvH : Poly := padd (pmap (rsc 32) (pmap rder (hpoly Small.sc))) [[6 * 2 ^ 86], [-(2 ^ 86)]]

private theorem dv_ok : rmag (rE (pat (-2) dvH)) * 1000 ≤ 11 * 2 ^ 89 ∧ pmag (pE (pmap rder dvH)) * 1000 ≤ 137 * 2 ^ 89 := by decide +kernel

/-- `H` near `x̂ ≤ 1/4` goes by `-(1 - a/2)`, up to 15%. -/
theorem H_step {t x y : ℝ} (ht : |t| ≤ 2) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 4) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 4) :
    |Small.sc.H t x - Small.sc.H t y + (6 - t) / 8 * (x - y)| ≤ 15 / 100 * |x - y| := by
  have P : (0 : ℝ) < 2 ^ 89 := by positivity
  obtain ⟨m1, m2⟩ := dv_ok
  have m1' : (rmag (rE (pat (-2) dvH)) : ℝ) * 1000 ≤ 11 * 2 ^ 89 := by exact_mod_cast m1
  have m2' : (pmag (pE (pmap rder dvH)) : ℝ) * 1000 ≤ 137 * 2 ^ 89 := by exact_mod_cast m2
  have dz : ∀ z ∈ Set.Icc (-2 : ℝ) (-1), |ev dvH t z| ≤ 148 / 1000 * 2 ^ 89 := fun z hz => by
    have k := (convex_Icc (-2 : ℝ) (-1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ev dvH t) (f' := ev (pmap rder dvH) t) (C := 137 / 1000 * 2 ^ 89)
      (fun w _ => (hasDerivAt_ev t dvH w).hasDerivWithinAt) (fun w hw => by
        have := abs_ev_le ht (abs_le.2 ⟨hw.1, by linarith only [hw.2]⟩ : |w| ≤ 2) (pmap rder dvH)
        rw [Real.norm_eq_abs]; linarith only [this, m2']) (⟨le_refl _, by norm_num⟩ : (-2 : ℝ) ∈ Set.Icc (-2 : ℝ) (-1)) hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hz.1] : 0 ≤ z - -2)] at k
    have e : |ev dvH t (-2)| ≤ 11 / 1000 * 2 ^ 89 := by
      have := abs_rv_le ht (pat (-2) dvH)
      rw [rv_pat] at this; push_cast at this; linarith only [this, m1']
    have a := abs_add_le (ev dvH t z - ev dvH t (-2)) (ev dvH t (-2))
    rw [sub_add_cancel] at a
    have b := mul_le_mul_of_nonneg_left (by linarith only [hz.2] : z - -2 ≤ 1) (by positivity : (0 : ℝ) ≤ 137 / 1000 * 2 ^ 89)
    linarith only [a, b, e, k]
  have ed : ∀ z, ev dvH t z = 32 * ev (pmap rder (hpoly Small.sc)) t z + (6 - t) * 2 ^ 86 := fun z => by
    unfold dvH; rw [ev_padd, ev_sc]; simp only [ev, rv]; push_cast; ring
  have k := (convex_Icc (-2 : ℝ) (-1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun z => ev (hpoly Small.sc) t z / 2 ^ 86 + (6 - t) / 32 * z)
    (f' := fun z => ev dvH t z / 2 ^ 91) (C := 148 / 4000) (fun w _ => by
      have h := ((hasDerivAt_ev t (hpoly Small.sc) w).div_const (2 ^ 86)).add ((hasDerivAt_id w).const_mul ((6 - t) / 32))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      rw [ed]; ring) (fun w hw => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 91), div_le_iff₀ (by positivity)]
      linarith only [dz w hw]) (⟨by linarith only [y0], by linarith only [y1]⟩ : 4 * y - 2 ∈ Set.Icc (-2 : ℝ) (-1)) (⟨by linarith only [x0], by linarith only [x1]⟩ : 4 * x - 2 ∈ Set.Icc (-2 : ℝ) (-1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hpoly_ev, hpoly_ev, show 4 * x - 2 - (4 * y - 2) = 4 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at k
  rw [show Small.sc.H t x - Small.sc.H t y + (6 - t) / 8 * (x - y) = Small.sc.H t x + (6 - t) / 32 * (4 * x - 2) - (Small.sc.H t y + (6 - t) / 32 * (4 * y - 2)) by ring]
  linarith only [k, abs_nonneg (x - y)]

/-! ## The variable -/

private theorem c34 : Fin64 (d64 4604930618986332160) ∧ val (d64 4604930618986332160) = 3 / 4 := by
  have := of_decodes (w := 4604930618986332160) (q := 3 / 4) (by decide +kernel); push_cast at this; exact this

/-- `y = x - 3/4` and what its rounding loses. -/
theorem y_sm {x : Binary64} (fx : Fin64 x) (x0 : 0 < val x) (x1 : val x ≤ 1) :
    Fin64 (x - d64 4604930618986332160) ∧ Fin64 (x - (x - d64 4604930618986332160 + d64 4604930618986332160)) ∧
      val (x - (x - d64 4604930618986332160 + d64 4604930618986332160)) = val x - 3 / 4 - val (x - d64 4604930618986332160) ∧
      (∃ k : ℤ, val (x - d64 4604930618986332160) * 2 ^ 200 = k) ∧ |val x - 3 / 4 - val (x - d64 4604930618986332160)| ≤ 1 / 2 ^ 54 ∧
      (1 / 4 ≤ val x → val (x - d64 4604930618986332160) = val x - 3 / 4) ∧ (val x ≤ 1 / 4 → -3 / 4 ≤ val (x - d64 4604930618986332160) ∧ val (x - d64 4604930618986332160) ≤ -1 / 2) ∧
      (val x ≤ 1 / 8 → val (x - d64 4604930618986332160) ≤ -5 / 8) ∧ (1 / 8 ≤ val x → -5 / 8 ≤ val (x - d64 4604930618986332160)) := by
  obtain ⟨c1, c2⟩ := c34
  have gx := onGrid_val fx
  obtain ⟨fy, vy, -⟩ := op_sub fx c1 (by rw [c2]; exact (abs_le.2 ⟨by linarith only [x0], by linarith only [x1]⟩ : |val x - 3 / 4| ≤ 1).trans (by norm_num))
  rw [c2] at vy
  have gr : ∃ k : ℤ, val (x - d64 4604930618986332160) * 2 ^ 200 = k := by
    rw [vy]; have := sub_grid (n := 3) gx x0.le (by norm_num); push_cast at this; exact this
  have g34 : OnGrid (3 / 4 : ℝ) := by have := onGrid_val c1; rwa [c2] at this
  have ex : 1 / 4 ≤ val x → val (x - d64 4604930618986332160) = val x - 3 / 4 := fun h => by
    rw [vy]; have := sub_exact (n := 3) (E := -2) gx (by norm_num) (by norm_num) (by norm_num; linarith only [h]) (abs_le.2 ⟨by push_cast; norm_num; linarith only [h], by push_cast; norm_num; linarith only [x1]⟩)
    push_cast at this; exact this
  have mono : ∀ {u v : ℝ}, u ≤ v → Model.roundAt fmt u ≤ Model.roundAt fmt v := fun h => Model.roundAt_mono fmt h
  have gc : ∀ n : ℤ, |n| < 2 ^ 53 → OnGrid ((n : ℝ) / 8) := fun n h => by
    have := onGrid_of_int n (-3) h (by norm_num); rw [show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num] at this; rwa [div_eq_mul_one_div]
  have rc : ∀ n : ℤ, |n| < 2 ^ 53 → Model.roundAt fmt ((n : ℝ) / 8) = n / 8 := fun n h => roundAt_of_onGrid (gc n h)
  have b1 : -3 / 4 ≤ val (x - d64 4604930618986332160) := by
    have := mono (show ((-6 : ℤ) : ℝ) / 8 ≤ val x - 3 / 4 by push_cast; linarith only [x0]); rw [rc _ (by norm_num), ← vy] at this; push_cast at this; linarith only [this]
  have b2 : val x ≤ 1 / 4 → val (x - d64 4604930618986332160) ≤ -1 / 2 := fun h => by
    have := mono (show val x - 3 / 4 ≤ ((-4 : ℤ) : ℝ) / 8 by push_cast; linarith only [h]); rw [rc _ (by norm_num), ← vy] at this; push_cast at this; linarith only [this]
  have b3 : val x ≤ 1 / 8 → val (x - d64 4604930618986332160) ≤ -5 / 8 := fun h => by
    have := mono (show val x - 3 / 4 ≤ ((-5 : ℤ) : ℝ) / 8 by push_cast; linarith only [h]); rw [rc _ (by norm_num), ← vy] at this; push_cast at this; linarith only [this]
  have b4 : 1 / 8 ≤ val x → -5 / 8 ≤ val (x - d64 4604930618986332160) := fun h => by
    have := mono (show ((-5 : ℤ) : ℝ) / 8 ≤ val x - 3 / 4 by push_cast; linarith only [h]); rw [rc _ (by norm_num), ← vy] at this; push_cast at this; linarith only [this]
  have er : |val x - 3 / 4 - val (x - d64 4604930618986332160)| ≤ 1 / 2 ^ 54 := by
    rcases le_total (1 / 4) (val x) with h | h
    · rw [ex h, sub_self, abs_zero]; positivity
    · rw [vy, abs_sub_comm]
      refine (sub_err (E := 0) (by norm_num) (by rw [zpow_zero]; exact abs_lt.2 ⟨by linarith only [x0], by linarith only [h]⟩)).trans (le_of_eq (by norm_num))
  -- the sum is exact
  have G : OnGrid (val (x - d64 4604930618986332160) + 3 / 4) := by
    rcases le_total (1 / 4) (val x) with h | h
    · rw [ex h, sub_add_cancel]; exact gx
    · have := ddl_first_exact (A := -(3 / 4)) (B := val x) (onGrid_neg g34) gx (by rw [abs_neg, abs_of_pos x0]; norm_num; linarith only [h])
      rw [show -(3 / 4) + val x = val x - 3 / 4 by ring, ← vy] at this
      have := onGrid_neg this
      rwa [show -(-(3 / 4) - val (x - d64 4604930618986332160)) = val (x - d64 4604930618986332160) + 3 / 4 by ring] at this
  have b5 : val (x - d64 4604930618986332160) ≤ 1 / 2 := by have := (abs_le.1 er).1; norm_num at this; linarith only [this, x1]
  have Ge := add_err_onGrid gx (onGrid_neg g34)
  rw [← sub_eq_add_neg, ← vy] at Ge
  generalize x - d64 4604930618986332160 = y at *
  obtain ⟨f2, v2, -⟩ := op_add fy c1 (by rw [c2]; exact (abs_le.2 ⟨by linarith only [b1], by linarith only [b5]⟩ : |val y + 3 / 4| ≤ 2).trans (by norm_num))
  rw [c2, roundAt_of_onGrid G] at v2
  have e : val x - (val y + 3 / 4) = val x - 3 / 4 - val y := by ring
  obtain ⟨f3, v3, -⟩ := op_sub fx f2 (by rw [v2, e]; exact er.trans (by norm_num))
  rw [v2, e, roundAt_of_onGrid Ge] at v3
  exact ⟨fy, f3, v3, gr, er, ex, fun h => ⟨b1, b2 h⟩, b3, b4⟩

/-! ## `H` -/

private theorem chalf : Fin64 (d64 4602678819172646912) ∧ val (d64 4602678819172646912) = 1 / 2 := by
  have := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this

/-- `H` as `ser1T` has it. -/
def smS (f : Bool) (T : FProg) (a x : Binary64) : Binary64 × Binary64 :=
  let r := SL.run (SL.flat (if f then fo1F else fo1N)) ([sArg f T.σ T.τ a, x - d64 4604930618986332160] ++ T.co.map SL.word)
  (r.getD 14 (SL.word 0), r.getD 0 (SL.word 0) + (x - (x - d64 4604930618986332160 + d64 4604930618986332160)) * (a * d64 4602678819172646912 - d64 4607182418800017408))

/-- The step's product, and the sum with the low word. -/
theorem hstep_ok {a yl S0 : Binary64} (fa : Fin64 a) (a0 : 0 < val a) (a1 : val a ≤ 1) (fl : Fin64 yl) (l1 : |val yl| ≤ 1 / 2 ^ 54) (f0 : Fin64 S0) (s0 : |val S0| ≤ 51 / 100 / 2 ^ 49) :
    Fin64 (S0 + yl * (a * d64 4602678819172646912 - d64 4607182418800017408)) ∧ |val (S0 + yl * (a * d64 4602678819172646912 - d64 4607182418800017408))| ≤ 1 / 2 ^ 49 ∧
      |val (S0 + yl * (a * d64 4602678819172646912 - d64 4607182418800017408)) - (val S0 - (1 - val a / 2) * val yl)| ≤ 1 / 1000 / 2 ^ 53 := by
  obtain ⟨h1, h2⟩ := chalf
  obtain ⟨o1, o2⟩ : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := one_val
  obtain ⟨f1, -, e1⟩ := op_mul fa h1 (by rw [h2, abs_of_pos (by linarith only [a0] : 0 < val a * (1 / 2))]; norm_num; linarith only [a1])
  rw [h2, abs_of_pos (by linarith only [a0] : 0 < val a * (1 / 2))] at e1
  have k1 := abs_le.1 e1
  obtain ⟨f2, -, e2⟩ := op_sub f1 o1 (by rw [o2]; norm_num at k1; exact (abs_le.2 ⟨by linarith only [k1.1, a0, a1], by linarith only [k1.2, a1]⟩ : |val (a * d64 4602678819172646912) - 1| ≤ 2).trans (by norm_num))
  rw [o2] at e2
  have c1 : |val (a * d64 4602678819172646912) - 1| ≤ 101 / 100 := by norm_num at k1; exact abs_le.2 ⟨by linarith only [k1.1, a0, a1], by linarith only [k1.2, a1]⟩
  generalize a * d64 4602678819172646912 - d64 4607182418800017408 = c at *
  generalize a * d64 4602678819172646912 = m at *
  have ec : |val c - -(1 - val a / 2)| ≤ 2 / 2 ^ 53 := by
    have := abs_add_le (val c - (val m - 1)) (val m - val a * (1 / 2))
    rw [show val c - (val m - 1) + (val m - val a * (1 / 2)) = val c - -(1 - val a / 2) by ring] at this
    norm_num at *; linarith only [this, e2, e1, c1, a1]
  have c2 : |val c| ≤ 2 := by
    have := abs_add_le (val c - -(1 - val a / 2)) (-(1 - val a / 2))
    rw [sub_add_cancel, abs_neg, abs_of_nonneg (by linarith only [a1] : 0 ≤ 1 - val a / 2)] at this
    linarith only [this, ec, a0, (by norm_num : (2 : ℝ) / 2 ^ 53 ≤ 1 / 2)]
  have p1 : |val yl * val c| ≤ 1 / 2 ^ 54 * 2 := by rw [abs_mul]; exact mul_le_mul l1 c2 (abs_nonneg _) (by positivity)
  obtain ⟨f3, -, e3⟩ := op_mul fl f2 (p1.trans (by norm_num))
  have ep : |val (yl * c) - -((1 - val a / 2) * val yl)| ≤ 1 / 2 ^ 80 := by
    have := abs_add_le (val (yl * c) - val yl * val c) (val yl * (val c - -(1 - val a / 2)))
    rw [show val (yl * c) - val yl * val c + val yl * (val c - -(1 - val a / 2)) = val (yl * c) - -((1 - val a / 2) * val yl) by ring, abs_mul] at this
    have k := mul_le_mul l1 ec (abs_nonneg _) (by positivity)
    norm_num at *; linarith only [this, k, e3, p1]
  have p3 : |val (yl * c)| ≤ 21 / 10 / 2 ^ 54 := by
    have := abs_add_le (val (yl * c) - val yl * val c) (val yl * val c)
    rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, e3, p1]
  have s3 := (abs_add_le (val S0) (val (yl * c))).trans (add_le_add s0 p3)
  obtain ⟨f4, -, e4⟩ := op_add f0 f3 (s3.trans (by norm_num))
  refine ⟨f4, ?_, ?_⟩
  · have := abs_add_le (val (S0 + yl * c) - (val S0 + val (yl * c))) (val S0 + val (yl * c))
    rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, e4, s3]
  · have := abs_add_le (val (S0 + yl * c) - (val S0 + val (yl * c))) (val (yl * c) - -((1 - val a / 2) * val yl))
    rw [show val (S0 + yl * c) - (val S0 + val (yl * c)) + (val (yl * c) - -((1 - val a / 2) * val yl)) = val (S0 + yl * c) - (val S0 - (1 - val a / 2) * val yl) by ring] at this
    norm_num at *; linarith only [this, e4, s3, ep]

private theorem exp_root {x c : ℝ} (n : ℕ) (n0 : n ≠ 0) (h : x * n ≤ 1) (c0 : 0 ≤ c) (hc : 27182818286 / 10000000000 ≤ c ^ n) : Real.exp x ≤ c := by
  refine le_of_pow_le_pow_left₀ n0 c0 ?_
  rw [← Real.exp_nat_mul]
  exact ((Real.exp_le_exp.2 (by linarith only [h] : (n : ℝ) * x ≤ 1)).trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 27182818286 / 10000000000))).trans hc

/-- From one box of the certificate. -/
private theorem box (f : Bool) {a x : Binary64} {M e Y h l u v : ℕ} (HC : SCert (hpoly Small.sc) (if f then fo1F else fo1N) Small.hco 14 0 hSb M e Y 0 200 h l u v)
    (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 < val a) (a1 : val a ≤ 1) (x0 : 0 < val x) (x1 : val x ≤ 1) (hM : |val a - 1 / 4| * 2 ^ 256 ≤ M) (he : e = 1 ∧ val a ≤ 1 / 2 ∨ e = 0 ∧ 1 / 2 ≤ val a)
    (hY : |val (x - d64 4604930618986332160)| * 2 ^ 256 ≤ Y) (hv : v ≤ 5100) (hh : h ≤ 30000) {δ : ℝ} (hδ : δ = if val x < 1 / 4 then 76 / 1000 else 1 / 1000) :
    Fin64 (smS f Small.hprog a x).1 ∧ Fin64 (smS f Small.hprog a x).2 ∧ |val (smS f Small.hprog a x).1| ≤ 1 ∧ |val (smS f Small.hprog a x).2| ≤ 1 / 2 ^ 49 ∧
      |val (smS f Small.hprog a x).1 + val (smS f Small.hprog a x).2 - Small.sc.H (4 * val a - 2) (val x)| ≤ ((h : ℝ) / 10000 + δ) / 2 ^ 53 := by
  obtain ⟨fy, fl, vl, gy, l1, ex, y1, -, -⟩ := y_sm fx x0 x1
  have HA := hArg f Small.hprog_ok one_val.1 one_val.2 fa fx a0 a1 x0 x1 (M := M) (f := e) (Y := 2 ^ 256) (e := 4 * 2 ^ 200) (g := 200) hM he (by
    have := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [x0], by linarith only [x1]⟩ : |val x - 3 / 4| ≤ 1) (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    push_cast; linarith only [this]) (.inl ⟨rfl, rfl⟩)
  have hz : |4 * (val (x - d64 4604930618986332160) + 3 / 4) - 2| ≤ 2 ∧ (val x < 1 / 4 → 0 ≤ val (x - d64 4604930618986332160) + 3 / 4 ∧ val (x - d64 4604930618986332160) + 3 / 4 ≤ 1 / 4) := by
    rcases le_or_gt (1 / 4) (val x) with h | h
    · rw [ex h]; exact ⟨abs_le.2 ⟨by linarith only [x0], by linarith only [x1]⟩, fun k => absurd h (not_le.2 k)⟩
    · have k := y1 h.le; exact ⟨abs_le.2 ⟨by linarith only [k.1], by linarith only [k.2]⟩, fun _ => ⟨by linarith only [k.1], by linarith only [k.2]⟩⟩
  have ey : ((hSb.a : ℝ) + hSb.b * (4 * (val (x - d64 4604930618986332160) + 3 / 4) - 2)) / hSb.D = val (x - d64 4604930618986332160) := by simp only [hSb]; push_cast; ring
  obtain ⟨f1, f2, -, -, b2, b3⟩ := HC.near (z := 4 * (val (x - d64 4604930618986332160) + 3 / 4) - 2) HA.ht hz.1 HA.fs fy HA.s1 HA.es HA.gs (by rw [ey]; exact hY)
    (by rw [ey, sub_self, abs_zero]; positivity) gy
  rw [hpoly_ev] at b3
  have hv' : (v : ℝ) ≤ 5100 := by exact_mod_cast hv
  obtain ⟨g1, g2, g3⟩ := hstep_ok (S0 := (SL.run (SL.flat (if f then fo1F else fo1N)) ([sArg f Small.hprog.σ Small.hprog.τ a, x - d64 4604930618986332160] ++ Small.hco.map SL.word)).getD 0 (SL.word 0))
    fa a0 a1 fl (by rw [vl]; exact l1) f2 (b2.trans (div_le_div_of_nonneg_right (by linarith only [hv']) (by positivity)))
  have HH := SC.H_abs Small.sc_ok3 HA.ht (abs_le.2 ⟨by linarith only [x0], by linarith only [x1]⟩ : |4 * val x - 2| ≤ 2)
  change Fin64 (smS f Small.hprog a x).1 at f1
  change |val (smS f Small.hprog a x).1 + _ - _| ≤ _ at b3
  change Fin64 (smS f Small.hprog a x).2 at g1
  change |val (smS f Small.hprog a x).2| ≤ _ at g2
  change |val (smS f Small.hprog a x).2 - _| ≤ _ at g3
  rw [vl] at g3
  generalize smS f Small.hprog a x = S at *
  have st : |Small.sc.H (4 * val a - 2) (val x) - Small.sc.H (4 * val a - 2) (val (x - d64 4604930618986332160) + 3 / 4) + (1 - val a / 2) * (val x - 3 / 4 - val (x - d64 4604930618986332160))| ≤ (δ - 1 / 1000) / 2 ^ 53 := by
    rw [hδ]
    split_ifs with k
    · have q := H_step HA.ht x0.le k.le (hz.2 k).1 (hz.2 k).2
      rw [show (6 - (4 * val a - 2)) / 8 = 1 - val a / 2 by ring, show val x - (val (x - d64 4604930618986332160) + 3 / 4) = val x - 3 / 4 - val (x - d64 4604930618986332160) by ring] at q
      refine q.trans ?_
      norm_num at l1 ⊢; linarith only [l1]
    · rw [ex (not_lt.1 k), sub_add_cancel, sub_self, sub_self, mul_zero, zero_add, abs_zero]; norm_num
  have tot : |val S.1 + val S.2 - Small.sc.H (4 * val a - 2) (val x)| ≤ ((h : ℝ) / 10000 + δ) / 2 ^ 53 := by
    generalize Small.sc.H (4 * val a - 2) (val x) = H1 at *
    generalize Small.sc.H (4 * val a - 2) (val (x - d64 4604930618986332160) + 3 / 4) = H2 at *
    rw [abs_le] at b3 g3 st ⊢
    rw [add_div, show δ / 2 ^ 53 = (δ - 1 / 1000) / 2 ^ 53 + 1 / 1000 / 2 ^ 53 by ring]
    exact ⟨by linarith only [b3.1, g3.1, st.2], by linarith only [b3.2, g3.2, st.1]⟩
  refine ⟨f1, g1, ?_, g2, tot⟩
  have hh' : (h : ℝ) ≤ 30000 := by exact_mod_cast hh
  have d1 : δ ≤ 1 := by rw [hδ]; split_ifs <;> norm_num
  have t1 : ((h : ℝ) / 10000 + δ) / 2 ^ 53 ≤ 4 / 2 ^ 53 := div_le_div_of_nonneg_right (by linarith only [hh', d1]) (by positivity)
  rw [abs_le] at HH tot g2 ⊢
  norm_num at t1 g2
  exact ⟨by linarith only [HH.1, tot.1, g2.2, t1], by linarith only [HH.2, tot.2, g2.1, t1]⟩

/-- **`H` in two words**, with what its error `h` costs against the slope. -/
theorem serH (f : Bool) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a0 : 0 < val a) (a1 : val a ≤ 1) (x0 : 0 < val x) (x1 : val x ≤ 1) :
    Fin64 (smS f Small.hprog a x).1 ∧ Fin64 (smS f Small.hprog a x).2 ∧ |val (smS f Small.hprog a x).1| ≤ 1 ∧ |val (smS f Small.hprog a x).2| ≤ 1 / 2 ^ 49 ∧
      ∃ h : ℝ, 0 ≤ h ∧ h ≤ 3 ∧ |val (smS f Small.hprog a x).1 + val (smS f Small.hprog a x).2 - Small.sc.H (4 * val a - 2) (val x)| ≤ h / 2 ^ 53 ∧
        1001 / 1000 * (h + 725 / 10000) * Real.exp (val x) ≤ 273 / 100 ∧ (val a ≤ 1 / 2 → 1001 / 1000 * (h + 725 / 10000) * Real.exp (val x) ≤ 6 / 5) := by
  obtain ⟨-, -, -, -, -, ex, y1, y2, y3⟩ := y_sm fx x0 x1
  have P : (0 : ℝ) ≤ 2 ^ 256 := by positivity
  -- the bounds of the boxes
  have MA : val a ≤ 1 / 2 → |val a - 1 / 4| * 2 ^ 256 ≤ (28948022309329048855892746252171976963317496166410141009864396001978282409984 : ℕ) := fun h => by
    have := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [a0], by linarith only [h]⟩ : |val a - 1 / 4| ≤ 1 / 4) P
    push_cast; norm_num at this ⊢; linarith only [this]
  have MB : |val a - 1 / 4| * 2 ^ 256 ≤ (86844066927987146567678238756515930889952488499230423029593188005934847229952 : ℕ) := by
    have := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [a0], by linarith only [a1]⟩ : |val a - 1 / 4| ≤ 3 / 4) P
    push_cast; norm_num at this ⊢; linarith only [this]
  have E : ∀ {h X : ℝ}, 0 ≤ h → Real.exp (val x) ≤ X → 1001 / 1000 * (h + 725 / 10000) * Real.exp (val x) ≤ 1001 / 1000 * (h + 725 / 10000) * X := fun h k => mul_le_mul_of_nonneg_left k (by linarith only [h])
  rcases le_or_gt (val x) (1 / 8) with h1 | h2
  · have X := exp_root (c := 113315 / 100000) 8 (by norm_num) (by push_cast; linarith only [h1]) (by norm_num) (by norm_num)
    have Y : |val (x - d64 4604930618986332160)| * 2 ^ 256 ≤ (86844066927987146567678238756515930889952488499230423029593188005934847229952 : ℕ) := by
      have k := y1 (by linarith only [h1])
      have k : -(3 / 4) ≤ val (x - d64 4604930618986332160) ∧ val (x - d64 4604930618986332160) ≤ 3 / 4 := ⟨by linarith only [k.1], by linarith only [k.2]⟩
      have := mul_le_mul_of_nonneg_right (abs_le.2 k) P
      push_cast; norm_num at this ⊢; linarith only [this]
    rcases le_or_gt (val a) (1 / 2) with h | h
    · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cA0 f) fa fx a0 a1 x0 x1 (MA h) (.inl ⟨rfl, h⟩) Y (by norm_num) (by norm_num) rfl
      have r6 := r5.trans (div_le_div_of_nonneg_right (by split_ifs <;> norm_num : _ ≤ (9781 / 10000 : ℝ)) (by positivity))
      have q := (E (h := 9781 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (6 : ℝ) / 5)
      exact ⟨r1, r2, r3, r4, 9781 / 10000, by norm_num, by norm_num, r6, q.trans (by norm_num), fun _ => q⟩
    · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cB0 f) fa fx a0 a1 x0 x1 MB (.inr ⟨rfl, h.le⟩) Y (by norm_num) (by norm_num) rfl
      have r6 := r5.trans (div_le_div_of_nonneg_right (by split_ifs <;> norm_num : _ ≤ (23239 / 10000 : ℝ)) (by positivity))
      have q := (E (h := 23239 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (273 : ℝ) / 100)
      refine ⟨r1, r2, r3, r4, 23239 / 10000, by norm_num, by norm_num, r6, q, fun k => ?_⟩
      exact absurd k (not_le.2 h)
  rcases le_or_gt (val x) (1 / 4) with h1 | h2'
  · have X := exp_root (c := 128403 / 100000) 4 (by norm_num) (by push_cast; linarith only [h1]) (by norm_num) (by norm_num)
    have Y : |val (x - d64 4604930618986332160)| * 2 ^ 256 ≤ (72370055773322622139731865630429942408293740416025352524660990004945706024960 : ℕ) := by
      have k : -(5 / 8) ≤ val (x - d64 4604930618986332160) ∧ val (x - d64 4604930618986332160) ≤ 5 / 8 := ⟨by linarith only [y3 h2.le], by linarith only [(y1 h1).2]⟩
      have := mul_le_mul_of_nonneg_right (abs_le.2 k) P
      push_cast; norm_num at this ⊢; linarith only [this]
    rcases le_or_gt (val a) (1 / 2) with h | h
    · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cA1 f) fa fx a0 a1 x0 x1 (MA h) (.inl ⟨rfl, h⟩) Y (by norm_num) (by norm_num) rfl
      have r6 := r5.trans (div_le_div_of_nonneg_right (by split_ifs <;> norm_num : _ ≤ (7713 / 10000 : ℝ)) (by positivity))
      have q := (E (h := 7713 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (6 : ℝ) / 5)
      exact ⟨r1, r2, r3, r4, 7713 / 10000, by norm_num, by norm_num, r6, q.trans (by norm_num), fun _ => q⟩
    · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cB1 f) fa fx a0 a1 x0 x1 MB (.inr ⟨rfl, h.le⟩) Y (by norm_num) (by norm_num) rfl
      have r6 := r5.trans (div_le_div_of_nonneg_right (by split_ifs <;> norm_num : _ ≤ (19378 / 10000 : ℝ)) (by positivity))
      have q := (E (h := 19378 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (273 : ℝ) / 100)
      refine ⟨r1, r2, r3, r4, 19378 / 10000, by norm_num, by norm_num, r6, q, fun k => ?_⟩
      exact absurd k (not_le.2 h)
  have h2 := h2'
  clear h2'
  rcases le_or_gt (val x) (1 / 2) with h1 | h2'
  · have X := exp_root (c := 164873 / 100000) 2 (by norm_num) (by push_cast; linarith only [h1]) (by norm_num) (by norm_num)
    have Y : |val (x - d64 4604930618986332160)| * 2 ^ 256 ≤ (57896044618658097711785492504343953926634992332820282019728792003956564819968 : ℕ) := by
      have k : -(1/2) ≤ val (x - d64 4604930618986332160) ∧ val (x - d64 4604930618986332160) ≤ 1/2 := by rw [ex (by linarith only [h2])]; exact ⟨by linarith only [h2], by linarith only [h1]⟩
      have := mul_le_mul_of_nonneg_right (abs_le.2 k) P
      push_cast; norm_num at this ⊢; linarith only [this]
    rcases le_or_gt (val a) (1 / 2) with h | h
    · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cA2 f) fa fx a0 a1 x0 x1 (MA h) (.inl ⟨rfl, h⟩) Y (by norm_num) (by norm_num) rfl
      rw [ite_eq_right (not_lt.2 (by linarith only [h2]))] at r5
      have r6 := r5.trans (by norm_num : _ ≤ (5260 / 10000 : ℝ) / 2 ^ 53)
      have q := (E (h := 5260 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (6 : ℝ) / 5)
      exact ⟨r1, r2, r3, r4, 5260 / 10000, by norm_num, by norm_num, r6, q.trans (by norm_num), fun _ => q⟩
    · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cB2 f) fa fx a0 a1 x0 x1 MB (.inr ⟨rfl, h.le⟩) Y (by norm_num) (by norm_num) rfl
      rw [ite_eq_right (not_lt.2 (by linarith only [h2]))] at r5
      have r6 := r5.trans (by norm_num : _ ≤ (15689 / 10000 : ℝ) / 2 ^ 53)
      have q := (E (h := 15689 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (273 : ℝ) / 100)
      refine ⟨r1, r2, r3, r4, 15689 / 10000, by norm_num, by norm_num, r6, q, fun k => ?_⟩
      exact absurd k (not_le.2 h)
  have h2 := h2'
  clear h2'
  have h1 := x1
  have X := exp_root (c := 271829 / 100000) 1 (by norm_num) (by push_cast; linarith only [h1]) (by norm_num) (by norm_num)
  have Y : |val (x - d64 4604930618986332160)| * 2 ^ 256 ≤ (28948022309329048855892746252171976963317496166410141009864396001978282409984 : ℕ) := by
    have k : -(1/4) ≤ val (x - d64 4604930618986332160) ∧ val (x - d64 4604930618986332160) ≤ 1/4 := by rw [ex (by linarith only [h2])]; exact ⟨by linarith only [h2], by linarith only [h1]⟩
    have := mul_le_mul_of_nonneg_right (abs_le.2 k) P
    push_cast; norm_num at this ⊢; linarith only [this]
  rcases le_or_gt (val a) (1 / 2) with h | h
  · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cA3 f) fa fx a0 a1 x0 x1 (MA h) (.inl ⟨rfl, h⟩) Y (by norm_num) (by norm_num) rfl
    rw [ite_eq_right (not_lt.2 (by linarith only [h2]))] at r5
    have r6 := r5.trans (by norm_num : _ ≤ (3211 / 10000 : ℝ) / 2 ^ 53)
    have q := (E (h := 3211 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (6 : ℝ) / 5)
    exact ⟨r1, r2, r3, r4, 3211 / 10000, by norm_num, by norm_num, r6, q.trans (by norm_num), fun _ => q⟩
  · obtain ⟨r1, r2, r3, r4, r5⟩ := box f (Cert.SerS.cB3 f) fa fx a0 a1 x0 x1 MB (.inr ⟨rfl, h.le⟩) Y (by norm_num) (by norm_num) rfl
    rw [ite_eq_right (not_lt.2 (by linarith only [h2]))] at r5
    have r6 := r5.trans (by norm_num : _ ≤ (9198 / 10000 : ℝ) / 2 ^ 53)
    have q := (E (h := 9198 / 10000) (by norm_num) X).trans (by norm_num : _ ≤ (273 : ℝ) / 100)
    refine ⟨r1, r2, r3, r4, 9198 / 10000, by norm_num, by norm_num, r6, q, fun k => ?_⟩
    exact absurd k (not_le.2 h)

end Mathri.Special.GammaIncInv.F64
