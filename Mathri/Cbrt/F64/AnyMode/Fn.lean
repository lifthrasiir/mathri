/-
The `_p15` and `_p24` tiers of the binary64 `cbrt` outside round-to-nearest, without a switch of the mode: their own
table programs (`Mathri.Cbrt.F64.tabFn` of degree 3 and 2), with FMA or without, run in the caller's mode. They are
within `2^15` and `2^24` ulp in every mode (`tab_spec`), with the integer program of `_cr` on the inputs that are not
normal.
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.F64.Any
public import Mathri.Cbrt.F64.P24.Gen
public import Mathri.Cbrt.F64.P15.Gen
public import Mathri.Cbrt.Promise
public import Mathri.F64.MulAddM
public import Mathri.Promise.Alt64
import Mathri.Cbrt.F64.Red
import Mathri.Cbrt.F64.TabM
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Cbrt.F64.AnyMode

open Mathri Mathri.IR Mathri.F64 Mathri.Cbrt Mathri.Cbrt.F64 Mathri.Real
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `t` in the mode `m`. -/
def tM (m : Mode) (b : Bool) (w : BitVec 64) : Binary64 := maM m b (cbSig w) (cbR w) (d64 wNeg1)

/-- `P` of degree 2, or 3, in the mode `m`, of `t`. -/
def pM (m : Mode) (b d3 : Bool) (t : Binary64) : Binary64 :=
  if d3 then
    maM m b (mul64M m t t) (maM m b (d64 TabPoly.w3_3) t (d64 TabPoly.w3_2))
      (maM m b (d64 TabPoly.w3_1) t (d64 TabPoly.w3_0))
  else mul64M m t (maM m b (d64 TabPoly.w2_2) t (d64 TabPoly.w2_1))

/-- The result in the mode `m` on the word `w` of a normal `x`. -/
def vM (m : Mode) (b d3 : Bool) (w : BitVec 64) : Binary64 := maM m b (dG w) (pM m b d3 (tM m b w)) (dG w)

/-- The program: that of the tier. -/
def anyFn (b d3 : Bool) : Fn1D :=
  if d3 then tabFn b .d3 fn "cbrt_p15_slow" "mathri_cbrt_p15_any"
  else tabFn b .d2 fn "cbrt_p24_slow" "mathri_cbrt_p24_any"

theorem anyFn_runM (m : Mode) (b d3 : Bool) (x : Binary64) :
    (anyFn b d3).runM m x = if dNormal (bits64 x) then vM m b d3 (bits64 x) else fn.runM m x := by
  cases d3 <;>
  · simp only [anyFn, Bool.false_eq_true, ite_false, ite_true]
    unfold tabFn dGLetsIR Fn1D.runM
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    refine if_congr Iff.rfl ?_ rfl
    cases b <;> rfl

/-! ## The errors -/

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

private theorem p2M_err (m : Mode) (b : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (pM m b false t) ∧ |val (pM m b false t) - TabPoly.poly2 (val t)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f1, q1, b1⟩ := coef TabPoly.q2_1_ok (1 / 2) (by unfold TabPoly.q2_1; norm_num [abs_le])
  obtain ⟨f2, q2, b2⟩ := coef TabPoly.q2_2_ok (1 / 8) (by unfold TabPoly.q2_2; norm_num [abs_le])
  push_cast at b1 b2
  simp only [pM, Bool.false_eq_true, ite_false]
  obtain ⟨fc, hc⟩ := maME m b f2 ft f1 q2 (self _) q1 b2 ht b1 (by norm_num)
  replace hc := hc.trans (show _ ≤ (1 : ℝ) / 2 ^ 51 by norm_num)
  have kc : |val (maM m b (d64 TabPoly.w2_2) t (d64 TabPoly.w2_1))| ≤ 1 :=
    (abs_le_of_sub hc).trans ((add_le_add_left ((abs_add_le _ _).trans (add_le_add (pm b2 ht) b1))
      _).trans (by norm_num))
  generalize maM m b (d64 TabPoly.w2_2) t (d64 TabPoly.w2_1) = c at *
  obtain ⟨fP, eP, -⟩ := rm_mul m ft fc ht kc (by norm_num)
  refine ⟨fP, ?_⟩
  rw [show val (mul64M m t c) - TabPoly.poly2 (val t) = (val (mul64M m t c) - val t * val c) +
    val t * (val c - ((TabPoly.q2_2 : ℝ) * val t + TabPoly.q2_1)) by unfold TabPoly.poly2; ring]
  refine (abs_add_le _ _).trans ?_
  have k1 := mul_le_mul_of_nonneg_left (pm ht kc) (by norm_num [u] : (0 : ℝ) ≤ 2 * u)
  exact (add_le_add (eP.trans (add_le_add_left k1 _)) (pm ht hc)).trans (by norm_num [u, η])

private theorem p3M_err (m : Mode) (b : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (pM m b true t) ∧ |val (pM m b true t) - TabPoly.poly3 (val t)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨f0, e0, b0⟩ := coef TabPoly.q3_0_ok (1 / 2 ^ 30) (by unfold TabPoly.q3_0; norm_num [abs_le])
  obtain ⟨f1, e1, b1⟩ := coef TabPoly.q3_1_ok (1 / 2) (by unfold TabPoly.q3_1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef TabPoly.q3_2_ok (1 / 8) (by unfold TabPoly.q3_2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef TabPoly.q3_3_ok (1 / 8) (by unfold TabPoly.q3_3; norm_num [abs_le])
  push_cast at b0 b1 b2 b3
  simp only [pM, ite_true]
  have k2 : |val t * val t| ≤ 1 / 40000 := (pm ht ht).trans (by norm_num)
  obtain ⟨g2, h2⟩ := mulM_err m ft ft (k2.trans (by norm_num))
  replace h2 := h2.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ 2 * u)) _).trans
      (show _ ≤ (1 : ℝ) / 2 ^ 60 by norm_num [u, η]))
  obtain ⟨g3, h3⟩ := maME m b f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have k3 : |(TabPoly.q3_3 : ℝ) * val t + TabPoly.q3_2| ≤ 1 / 4 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maME m b f1 ft f0 e1 (self _) e0 b1 ht b0 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 56 by norm_num)
  have k4 : |(TabPoly.q3_1 : ℝ) * val t + TabPoly.q3_0| ≤ 1 / 300 :=
    (abs_add_le _ _).trans ((add_le_add (pm b1 ht) b0).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maME m b g2 g3 g4 h2 h3 h4 k2 k3 k4 (by norm_num)
  refine ⟨g5, ?_⟩
  rw [show TabPoly.poly3 (val t) = val t * val t * ((TabPoly.q3_3 : ℝ) * val t + TabPoly.q3_2) +
      ((TabPoly.q3_1 : ℝ) * val t + TabPoly.q3_0) by unfold TabPoly.poly3; ring]
  exact h5.trans (by norm_num)

/-- **The result on a normal `x`**, relatively, in every mode. -/
private theorem vM_err (m : Mode) (b d3 : Bool) {x : Binary64} (h : dNormal (bits64 x)) :
    Fin64 (vM m b d3 (bits64 x)) ∧ |val (vM m b d3 (bits64 x)) - Mathri.Real.cbrt (val x)| ≤
      (if d3 then 99 / 100 * 2 ^ 15 / 2 ^ 53 else 99 / 100 * 2 ^ 24 / 2 ^ 53) *
        |Mathri.Real.cbrt (val x)| := by
  obtain ⟨-, -, W, V, R⟩ := w_red h
  obtain ⟨ft, et⟩ := t_errM m b R.fs R.fr R.t
  change Fin64 (tM m b (bits64 x)) at ft
  change |val (tM m b (bits64 x)) - _| ≤ _ at et
  have ht : |val (tM m b (bits64 x))| ≤ 29901 / 6553600 :=
    (abs_le_of_sub et).trans ((add_le_add R.t (show (1 : ℝ) / 2 ^ 49 ≤ 1 / 6553600 by norm_num)).trans
      (by norm_num))
  have hwc := R.wc
  have hW := R.w
  unfold vM
  generalize tM m b (bits64 x) = t at *
  generalize val (cbSig (bits64 x)) * val (cbR (bits64 x)) = X at *
  -- a polynomial whose cube is near `1 + t`
  have near : ∀ {p e : ℝ}, |(1 + p) ^ 3 - (1 + val t)| ≤ e → e ≤ 1 / 2000 →
      |p - W| ≤ (e + 1 / 2 ^ 48) / (298 / 100) := fun {p e} hc he => by
    have c := near_of_cube (A := 1 + p) (B := 1 + W) (by rwa [add_sub_cancel_left]) (e := e + 1 / 2 ^ 48) (by
      rw [show (1 + p) ^ 3 - (1 + W) ^ 3 = ((1 + p) ^ 3 - (1 + val t)) + (val t - (X - 1)) +
        -((1 + W) ^ 3 - X) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      have n : (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 48 := by norm_num
      linarith only [hc, et, hwc, n]) (by
      have n : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2000 := by norm_num
      linarith only [he, n])
    rwa [show 1 + p - (1 + W) = p - W by ring] at c
  obtain ⟨E, hE, fP, eW⟩ : ∃ E : ℝ, (E + 1 / 2 ^ 51) * (1000 / 998) ≤
      (if d3 then 99 / 100 * 2 ^ 15 / 2 ^ 53 else 99 / 100 * 2 ^ 24 / 2 ^ 53) ∧ Fin64 (pM m b d3 t) ∧
      |val (pM m b d3 t) - W| ≤ E := by
    have ht' := ht.trans (show (29901 : ℝ) / 6553600 ≤ 1 / 200 by norm_num)
    cases d3
    · obtain ⟨f, e⟩ := p2M_err m b ft ht'
      exact ⟨_, by norm_num, f, (abs_sub_le _ _ _).trans (add_le_add e (near (TabPoly.cube2 ht) (by norm_num)))⟩
    · obtain ⟨f, e⟩ := p3M_err m b ft ht'
      exact ⟨_, by norm_num, f, (abs_sub_le _ _ _).trans (add_le_add e (near (TabPoly.cube3 ht) (by norm_num)))⟩
  have hE1 : E ≤ 1 / 1000 := by
    have : (if d3 then 99 / 100 * 2 ^ 15 / 2 ^ 53 else 99 / 100 * 2 ^ 24 / 2 ^ 53 : ℝ) ≤ 1 / 1000 := by
      cases d3 <;> norm_num
    have n : (0 : ℝ) < 1 / 2 ^ 51 := by positivity
    have : 0 ≤ E := (abs_nonneg _).trans eW
    linarith only [hE, n, this, ‹(if d3 then _ else _ : ℝ) ≤ 1 / 1000›]
  obtain ⟨f, e⟩ := out_errM m b R.fg fP R.g1 R.g2 ((abs_le_of_sub eW).trans (by linarith only [hW, hE1]))
  refine ⟨f, ?_⟩
  have g0 := abs_nonneg (val (dG (bits64 x)))
  have hW' := abs_le.1 hW
  rw [R.v]
  generalize val (dG (bits64 x)) = g at *
  have e3 : |g * (1 + val (pM m b d3 t)) - g * (1 + W)| ≤ |g| * E := by
    rw [show g * (1 + val (pM m b d3 t)) - g * (1 + W) = g * (val (pM m b d3 t) - W) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left eW g0
  have h1 : 998 / 1000 * |g| ≤ |g * (1 + W)| := by
    rw [abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
    have := mul_le_mul_of_nonneg_left hW'.1 g0
    linarith only [this, g0]
  refine (abs_sub_le _ _ _).trans ((add_le_add e e3).trans ?_)
  have h2 := mul_le_mul_of_nonneg_right hE (abs_nonneg (g * (1 + W)))
  refine le_trans ?_ h2
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (E + 1 / 2 ^ 51) * (1000 / 998) by
      have : 0 ≤ E := (abs_nonneg _).trans eW
      positivity)
  refine le_trans (le_of_eq ?_) h3
  ring

/-! ## The promise -/

/-- **The program keeps the promise of its tier in every mode.** -/
theorem tab_spec (b d3 : Bool) (m : Mode) : CbrtSpec64 ((anyFn b d3).runM m) (if d3 then 15 else 24) := by
  have hp : (0 : ℤ) ≤ if d3 then 15 else 24 := by cases d3 <;> norm_num
  obtain ⟨hin, e1, e2, e3, e4⟩ := CR.Any.any hp m
  have hslow : ∀ {x : Binary64}, ¬ (Fin64 x ∧ val x ≠ 0) → (anyFn b d3).runM m x = fn.runM m x := by
    intro x hx
    rw [anyFn_runM, ite_eq_right]
    intro h
    obtain ⟨fx, h0, -⟩ := w_red h
    exact hx ⟨fx, h0⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [anyFn_runM]
    by_cases h : dNormal (bits64 x)
    · rw [ite_eq_left h]
      obtain ⟨f, e⟩ := vM_err m b d3 h
      refine ⟨f, e.trans ?_⟩
      have hu := ulp_ge (Mathri.Real.cbrt (val x))
      have h0 := abs_nonneg (Mathri.Real.cbrt (val x))
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
      cases d3
      · simp only [Bool.false_eq_true, ite_false]
        rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_num]
        linarith only [hu, h0]
      · simp only [ite_true]
        rw [show (2 : ℝ) ^ (15 : ℤ) = 2 ^ 15 by norm_num]
        linarith only [hu, h0]
    · rw [ite_eq_right h]; exact hin x hx
  · rw [hslow (fun h => absurd h.1 (by decide))]; exact e1
  · rw [hslow (fun h => absurd h.1 (by decide))]; exact e2
  · rw [hslow (fun h => sp64_nan_not_fin hx h.1)]; exact e3 x hx
  · rw [hslow (fun h => h.2 h0)]; exact e4 x hx h0

/-! ## The registrations -/

/-- `mathri_cbrt_p24` with FMA. -/
def p24 : AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt P24.Gen.p24, anyFn true false,
    wEvery64, fun m _ => Any.alt_spec P24.Gen.p24.sound (tab_spec true false) m, "Mathri.Cbrt.F64.AnyMode.p24"⟩

/-- `mathri_cbrt_p24` without FMA. -/
def p24NoFma : AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt P24.Gen.p24NoFma, anyFn false false,
    wEvery64, fun m _ => Any.alt_spec P24.Gen.p24NoFma.sound (tab_spec false false) m,
    "Mathri.Cbrt.F64.AnyMode.p24NoFma"⟩

/-- `mathri_cbrt_p15` with FMA. -/
def p15 : AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt P15.Gen.p15, anyFn true true,
    wEvery64, fun m _ => Any.alt_spec P15.Gen.p15.sound (tab_spec true true) m, "Mathri.Cbrt.F64.AnyMode.p15"⟩

/-- `mathri_cbrt_p15` without FMA. -/
def p15NoFma : AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt P15.Gen.p15NoFma, anyFn false true,
    wEvery64, fun m _ => Any.alt_spec P15.Gen.p15NoFma.sound (tab_spec false true) m,
    "Mathri.Cbrt.F64.AnyMode.p15NoFma"⟩

end Mathri.Cbrt.F64.AnyMode
