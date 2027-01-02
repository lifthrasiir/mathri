/-
`mathri_log1mexpf_in` in the caller's rounding mode (`Mathri.TryIn`): for `-82 < x < 0` the ends cut
out of `-log(1 + e^x/(1 - e^x))`, a binary64 value within `2^-39` relatively, where `1 - e^x` is a
polynomial above `-2^-10`; `[-2^-149, -0]` from `-104` down; NaN near a binary32 and on the other
arguments, which the round-to-nearest program takes.
-/
module

public import Mathri.Special.Logistic.F32.IN.AnyMode
public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Exprel.F32.IN.LmD
import Mathri.Special.Logistic.F32.ExpMode
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F32.Dual
import Mathri.F32.Decode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel.F32.IN.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 nanEnds nanEndsIR nanEndsIR_evalM NaNOr cutTryIR cutF truncF truncIR
  cutTryIR_evalM inf32 ninf32)
open Mathri.FastM (Range)
open Mathri.Special.Logistic
open Mathri.Special.Logistic.F32.IN.AnyMode (logOf logOf_rel l1pName wd mag_bounds)
open Mathri.Special.Logistic.F32 (expFn expFn_relM)

set_option exponentiation.threshold 2000

/-- The half-width of the refused interval, in binary64 ulps. -/
def wT15 : BitVec 32 := 0x8000#32

/-- `0 < |x| < 82`. -/
def lmR : Range := { lo := 1, hi := 0x42a40000 }

/-- `log(1 - e^y)` for `y0 < 0`, in the context `[y0]`; `y = -1` for another `y0` (a masked lane). -/
def lmIR1 (f : Bool) : Exp [.f64] .f64 :=
  .note (.rem "log(1 - e^y) = -log(1 + e^y/d), with d = 1 - e^y, a polynomial above -2^-10.") <|
  .let_ "y" (.ite (.lt64 (v# 0) (.f64 0)) (v# 0) (.f64 wNeg))
  (.let_ "e" (.call (ps := [.f64]) (expFn f).name .hot (expFn f).body (.tcons (v# 0) .tnil))
  (.let_ "p" (.add64 (.f64 wOne) (.mul64 (v# 1) (.add64 (.f64 wC2)
      (.mul64 (v# 1) (.add64 (.f64 wC3) (.mul64 (v# 1) (.f64 wC4)))))))
  (.let_ "d" (.ite (.lt64 (.f64 wSmall) (v# 2))
      (.mul64 (.mul64 (.f64 wNeg) (v# 2)) (v# 0)) (.sub64 (.f64 wOne) (v# 1)))
  (.let_ "l" (.call (ps := [.f64]) (l1pName f) .dontCare (l1pMIR (logOf f))
      (.tcons (.div64 (v# 2) (v# 0)) .tnil))
  (.mul64 (.f64 wNeg) (v# 0))))))

/-- The model of the kernel. -/
noncomputable def lmM (f : Bool) (m : Mode) (y0 : Binary64) : Binary64 :=
  let y := if y0 < d64 0 then y0 else d64 wNeg
  let e := (expFn f).runM m y
  ExecFloat.Binary.mul (d64 wNeg)
    (l1pM m ((logOf f).runM m) (ExecFloat.Binary.div e (lmD m y e) m)) m

theorem lmIR1_evalM (f : Bool) (m : Mode) (y0 : Binary64) :
    (lmIR1 f).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y0 .nil) = lmM f m y0 := by
  unfold lmM lmD lmP
  simp only [← l1pMIR_evalM]
  simp only [lmIR1, Exp.evalM, Env.get, Env.pushT, List.reverseAux, Fn1D.runM, decide_eq_true_eq]

/-- The kernel, in the context `[ux, x]`. -/
def lmKerIR (f : Bool) : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f64]) (if f then "log1mexpf_any" else "log1mexpf_nofma_any") .hot (lmIR1 f)
    (.tcons (.ext (v# 1)) .tnil)

noncomputable def lmK (f : Bool) (m : Mode) (x : Binary32) : Binary64 := lmM f m (extM m x)

theorem lmKerIR_evalM (f : Bool) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (lmKerIR f).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lmK f m x := by
  unfold lmK
  rw [← lmIR1_evalM]
  simp only [lmKerIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rfl

/-- `[-2^-149, -0]`. -/
def mzeroIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word 0x80000001#32)) (.tcons (.ofBits (.word 0x80000000#32)) .tnil)

/-- The program, in the context `[ux, x]`. -/
def lmIR (f : Bool) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The ends are cut out of log(1 - e^x) for -82 < x < 0, [-2^-149, -0] from -104") <|
  .note (.rem "down. NaN where the round-to-nearest program has to decide.") <|
  .ite (.ult (v# 0) (.word 0x80000000#32)) nanEndsIR
    (cutTryIR lmR wT15 (lmKerIR f)
      (.ite (.ult (.isub (v# 0) (.word 0xc2d00000#32)) (.word 0x3cb00000#32)) mzeroIR nanEndsIR))

def log1mexpfAnyFn (f : Bool) : Fn1I := ⟨"mathri_log1mexpf_in", .let_ "ux" (.bits (v# 0)) (lmIR f)⟩

def mzeroF (x : Binary32) : Binary32 × Binary32 :=
  if (wd x - 0xc2d00000#32).toNat < 0x3cb00000 then
    (ExecFloat.Binary.ofNatBits 0x80000001, ExecFloat.Binary.ofNatBits 0x80000000)
  else nanEnds

noncomputable def lmF (f : Bool) (m : Mode) (x : Binary32) : Binary32 × Binary32 :=
  if (wd x).toNat < 0x80000000 then nanEnds else cutF lmR wT15 (lmK f m) mzeroF x

theorem log1mexpfAny_runM (f : Bool) (m : Mode) (x : Binary32) :
    (log1mexpfAnyFn f).runM m x = lmF f m x := by
  have c1 : (0x80000000#32 : BitVec 32).toNat = 0x80000000 := by decide
  have c3 : (0x3cb00000#32 : BitVec 32).toNat = 0x3cb00000 := by decide
  have hz : (Exp.ite (.ult (.isub (v# 0) (.word 0xc2d00000#32)) (.word 0x3cb00000#32)) mzeroIR
        nanEndsIR : Exp [.u32, .f32] (.tup [.f32, .f32])).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wd x) (.cons x .nil)) =
      ((mzeroF x).1, (mzeroF x).2, ()) := by
    unfold mzeroF
    by_cases h : (wd x - 0xc2d00000#32).toNat < 0x3cb00000
    · simp only [Exp.evalM, Env.get, c3, h, decide_true, ite_true, mzeroIR]
      rfl
    · simp only [Exp.evalM, Env.get, c3, h, decide_false, ite_false,
        Bool.false_eq_true, nanEndsIR_evalM]
  have hc := cutTryIR_evalM m lmR wT15 (lmKerIR_evalM f m) x hz
  have e : (lmIR f).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wd x) (.cons x .nil)) = ((lmF f m x).1, (lmF f m x).2, ()) := by
    unfold lmF
    by_cases h : (wd x).toNat < 0x80000000
    · simp only [lmIR, Exp.evalM, Env.get, c1, h, decide_true, ite_true,
        nanEndsIR_evalM]
    · simp only [lmIR, Exp.evalM, Env.get, c1, h, decide_false, ite_false,
        Bool.false_eq_true]
      exact hc
  exact Prod.ext (congrArg (fun p => p.1) e) (congrArg (fun p => p.2.1) e)

theorem lmK_rel (f : Bool) (m : Mode) {x : Binary32} (hx : Fin32 x) (h0 : F32.val x < 0)
    (h1 : -82 ≤ F32.val x) :
    1 / 2 ^ 120 ≤ |log1mexp (F32.val x)| ∧ |log1mexp (F32.val x)| ≤ 2 ^ 20 ∧ Fin64 (lmK f m x) ∧
      |val (lmK f m x) - log1mexp (F32.val x)| ≤ 1 / 2 ^ 39 * |log1mexp (F32.val x)| := by
  obtain ⟨fx, vx⟩ := ext_spec hx
  rw [← extM_eq m hx] at fx vx
  have vmin : 1 / 2 ^ 149 ≤ -F32.val x := by
    have := F32.min_le_abs_val hx h0.ne
    rw [abs_of_neg h0, zpow_neg] at this
    rw [one_div]; exact_mod_cast this
  set t := F32.val x with ht
  set X := extM m x
  obtain ⟨z0f, z0v⟩ := cst (w := 0) (q := 0) (by decide +kernel)
  push_cast at z0v
  have c0 : X < d64 0 := (Mathri.F64.lt_iff fx z0f).2 (by rw [z0v, vx]; exact h0)
  have hK : lmK f m x = ExecFloat.Binary.mul (d64 wNeg) (l1pM m ((logOf f).runM m)
      (ExecFloat.Binary.div ((expFn f).runM m X) (lmD m X ((expFn f).runM m X)) m)) m := by
    unfold lmK lmM
    simp (config := { zeta := true }) only []
    rw [ite_eq_left (show extM m x < d64 0 from c0)]
  rw [hK]
  obtain ⟨ef, ee⟩ := expFn_relM f m fx (by
    rw [vx, abs_of_neg h0]; linarith only [h1])
  obtain ⟨df, de⟩ := lmD_rel m fx (by rw [vx]; exact h0)
    (by rw [vx]; exact vmin) ef ee
  rw [vx] at ee de
  set e := (expFn f).runM m X
  set d := lmD m X e
  have E0 := Real.exp_pos t
  have E1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 h0
  have l2 := Real.log_two_gt_d9
  have El : 1 / 2 ^ 119 ≤ Real.exp t := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 119 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, h1]
  set D := 1 - Real.exp t with hD
  have D0 : 0 < D := by rw [hD]; linarith only [E1]
  have D1 : D ≤ 1 := by rw [hD]; linarith only [E0]
  have Dmin : 1 / 2 ^ 150 ≤ D := by
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.add_one_le_exp (-t)
    have h4 := mul_le_mul_of_nonneg_left h3 E0.le
    rw [h2] at h4
    have hh : 1 / 2 ≤ Real.exp t ∨ 1 / 2 ≤ D := by
      rcases le_total (1 / 2) (Real.exp t) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hD]; linarith only [h])
    have b : (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 149 * (1 / 2) := by
      rw [div_mul_div_comm, one_mul, ← pow_succ]
    rcases hh with h | h
    · have := mul_le_mul h vmin (by positivity) E0.le
      rw [hD]; linarith only [this, h4, b]
    · refine le_trans ?_ h
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have e41 : |val e - Real.exp t| ≤ 1 / 2 ^ 41 * Real.exp t :=
    ee.trans (mul_le_mul_of_nonneg_right (by norm_num) E0.le)
  obtain ⟨dp, qe⟩ := quot_relD E0 D0 (by positivity) (by norm_num) e41 de
  set T := Real.exp t / D with hT
  have Tl : 1 / 2 ^ 119 ≤ T := by
    rw [hT, le_div_iff₀ D0]
    exact le_trans (mul_le_of_le_one_right (by positivity) D1) El
  have Tu : T ≤ 2 ^ 150 := by
    rw [hT, div_le_iff₀ D0]
    have := mul_le_mul_of_nonneg_left Dmin (by positivity : (0 : ℝ) ≤ 2 ^ 150)
    rw [mul_one_div_cancel (by positivity)] at this
    exact E1.le.trans this
  have T0 : 0 ≤ T := le_trans (by positivity) Tl
  set q := val e / val d with hq
  have kT := mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) * (1 / 2 ^ 41) ≤ 1 / 2) T0
  obtain ⟨q1, q2⟩ := abs_le.1 qe
  have qu : q ≤ 2 * T := by linarith only [q2, kT, T0]
  have ql : T / 2 ≤ q := by linarith only [q1, kT]
  have ql' : 1 / 2 ^ 120 ≤ q := by
    have b : (1 : ℝ) / 2 ^ 120 = 1 / 2 ^ 119 / 2 := by rw [div_div, ← pow_succ]
    linarith only [ql, Tl, b]
  have q0 : 0 ≤ q := le_trans (by positivity) ql'
  have p151 : 2 * T ≤ 2 ^ 151 := by rw [pow_succ' 2 150]; linarith only [Tu]
  obtain ⟨ft, et⟩ := div_errM m ef df (by linarith only [dp]) (by
    rw [← hq, abs_of_nonneg q0]
    exact (qu.trans p151).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [← hq] at et
  have et' := rel_of_errM et (le_trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) ql')
  set w := ExecFloat.Binary.div e d m
  obtain ⟨w1, w2⟩ := abs_le.1 et'
  have kq := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2) q0
  have wl : 1 / 2 ^ 899 ≤ val w := by
    have a : (1 : ℝ) / 2 ^ 899 ≤ 1 / 2 ^ 121 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have b : (1 : ℝ) / 2 ^ 121 = 1 / 2 ^ 120 / 2 := by rw [div_div, ← pow_succ]
    linarith only [a, b, w1, kq, ql']
  have wu : val w ≤ 2 ^ 200 := by
    have a : (2 : ℝ) ^ 152 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_succ' 2 151] at a
    linarith only [w2, kq, qu, p151, q0, a]
  obtain ⟨lf, le⟩ := l1pM_rel m (logOf_rel f m) ft wl wu
  have wT' : |val w - T| ≤ (3 * (1 / 2 ^ 41) + 1 / 2 ^ 50) * T := by
    have a := abs_sub_le (val w) q T
    have b := mul_le_mul_of_nonneg_left qu (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    have c : (1 : ℝ) / 2 ^ 51 * (2 * T) = 1 / 2 ^ 50 * T := by ring
    linarith only [a, b, c, et', qe]
  have le' := log1p_rel T0 (by positivity) (by norm_num) wT'
  -- `log(1 - e^t) = -log(1 + T)`
  have hy : log1mexp t = -Real.log (1 + T) := by
    have e1 : 1 + T = D⁻¹ := by
      rw [hT, inv_eq_one_div, eq_div_iff D0.ne', add_mul, one_mul, div_mul_cancel₀ _ D0.ne', hD]
      ring
    rw [e1, Real.log_inv, neg_neg]
    rfl
  have F0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (le_add_of_nonneg_right T0)
  have Fl : 1 / 2 ^ 120 ≤ Real.log (1 + T) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + T by linarith only [T0])
    refine le_trans ?_ h
    have e1 : 1 - (1 + T)⁻¹ = Real.exp t := by
      have : 1 + T = D⁻¹ := by
        rw [hT, inv_eq_one_div, eq_div_iff D0.ne', add_mul, one_mul, div_mul_cancel₀ _ D0.ne',
          hD]
        ring
      rw [this, inv_inv, hD]; ring
    rw [e1]
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) El
  have Fu : Real.log (1 + T) ≤ 2 ^ 20 := by
    have h2 : Real.log (1 + T) ≤ Real.log (2 ^ 151) := by
      refine Real.log_le_log (by linarith only [T0]) ?_
      have a : (1 : ℝ) ≤ 2 ^ 150 := one_le_pow₀ (by norm_num)
      rw [pow_succ' 2 150]; linarith only [a, Tu]
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    have c : (151 : ℝ) * 0.6931471808 ≤ 2 ^ 20 := by norm_num
    linarith only [h2, this, c]
  set l := l1pM m ((logOf f).runM m) w
  have tot : |val l - Real.log (1 + T)| ≤ 1 / 2 ^ 39 * Real.log (1 + T) := by
    have G0 : 0 ≤ Real.log (1 + val w) :=
      Real.log_nonneg (le_add_of_nonneg_right (le_trans (by positivity) wl))
    have r := rel_trans (A := Real.log (1 + T)) (v := Real.log (1 + val w)) (w := val l)
      (d := 101 / 100 * (3 * (1 / 2 ^ 41) + 1 / 2 ^ 50)) (e := 1 / 2 ^ 44) (by positivity) le' le
    exact r.trans (mul_le_mul_of_nonneg_right (by norm_num) F0)
  obtain ⟨nf, nv⟩ := cst (w := wNeg) (q := -1) (by decide +kernel)
  push_cast at nv
  have pr : val (d64 wNeg) * val l = -val l := by rw [nv]; ring
  obtain ⟨pf, pv⟩ := mulM_spec m nf lf (by
    rw [pr, abs_neg, two_1023]
    obtain ⟨a, b⟩ := abs_le.1 tot
    have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 39 ≤ 1) F0
    rw [abs_le]
    have big : (2 : ℝ) ^ 21 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_succ' 2 20] at big
    constructor <;> linarith only [a, b, k, Fu, F0, big])
  have pv' : val (ExecFloat.Binary.mul (d64 wNeg) l m) = -val l := by
    rw [pv, pr]
    have g := onGrid_neg (onGrid_val lf)
    obtain ⟨a, b⟩ := roundAtM_between m g g (z := -val l) le_rfl le_rfl
    exact le_antisymm b a
  rw [hy, abs_neg, abs_of_nonneg F0]
  refine ⟨Fl, Fu, pf, ?_⟩
  rw [pv', show -val l - -Real.log (1 + T) = -(val l - Real.log (1 + T)) by ring, abs_neg]
  exact tot

theorem lm_nanOr (f : Bool) (m : Mode) (x : Binary32) :
    NaNOr LmDom log1mexp x (lmF f m x) := by
  have hw := F32.bits32_lt x
  have w82 : F32.wordAbs32 0x42a40000 = 82 := by norm_num [F32.wordAbs32]
  have w104 : F32.wordAbs32 0x42d00000 = 104 := by norm_num [F32.wordAbs32]
  have wdn : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold Mathri.Special.Logistic.F32.IN.AnyMode.wd
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  unfold lmF
  split_ifs with h1
  · exact F32.nanOr_nan _ _ x
  rw [wdn] at h1
  unfold cutF
  split_ifs with h
  · obtain ⟨hx, a, b⟩ := mag_bounds (R := lmR) (by decide) (by decide) h
    change 1 ≤ _ at a
    have sgn := F32.val_word_sign x hx
    have v0 : F32.val x < 0 :=
      lt_of_le_of_ne (sgn.2.1 (by omega)) (sgn.2.2.1 (by omega))
    have v1 := (F32.word_cmp32 hx (c := 0x42a40000) (by norm_num)).1 b
    rw [w82, abs_of_neg v0] at v1
    obtain ⟨y1, y2, fk, e⟩ := lmK_rel f m hx v0 (by linarith only [v1])
    have hw15 : wT15.toNat = 2 ^ 15 := by decide
    have cut := cut_at (T := wT15) (ε := 1 / 2 ^ 39) (K := lmK f m x)
      (Y := log1mexp (F32.val x)) (by omega) (by rw [hw15]; norm_num) (by positivity)
      (by rw [hw15]; norm_num) (by norm_num) (by
        have t : (2 : ℝ) ^ (-120 : ℤ) = 1 / 2 ^ 120 := by
          rw [zpow_neg, one_div, ← zpow_natCast]; norm_num
        rw [t]; exact y1) (by
        rw [show (127 : ℤ) = ((127 : ℕ) : ℤ) by norm_num, zpow_natCast]
        exact y2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) fk e
    exact cut.imp_right fun h => ⟨hx, v0, h⟩
  unfold mzeroF
  split_ifs with hz
  · rw [BitVec.toNat_sub, wdn] at hz
    simp only [BitVec.toNat_ofNat] at hz
    have a : 0xc2d00000 ≤ ExecFloat.Binary.toNatBits x := by omega
    have b : ExecFloat.Binary.toNatBits x < 0xff800000 := by omega
    have hx : Fin32 x := F32.fin_of_magword (by omega)
    have sgn := F32.val_word_sign x hx
    have v0 : F32.val x < 0 :=
      lt_of_le_of_ne (sgn.2.1 (by omega)) (sgn.2.2.1 (by omega))
    have c := F32.word_cmp32 hx (c := 0x42d00000) (by norm_num)
    have h104 : 104 ≤ |F32.val x| := by
      rcases (show 0x42d00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega).eq_or_lt with
        h | h
      · have := c.2.1 h.symm; rw [w104] at this; exact this.ge
      · have := c.2.2 h; rw [w104] at this; exact this.le
    rw [abs_of_neg v0] at h104
    have E0 := Real.exp_pos (F32.val x)
    have l2 := Real.log_two_lt_d9
    have E150 : Real.exp (F32.val x) < 1 / 2 ^ 150 := by
      rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 150 by positivity)]
      refine Real.exp_lt_exp.2 ?_
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, h104]
    have half : (1 : ℝ) / 2 ^ 150 ≤ 1 / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have D0 : 0 < 1 - Real.exp (F32.val x) := by linarith only [E150, half]
    refine Or.inr ⟨hx, v0, F32.enclX_min_neg ?_ ?_⟩
    · unfold log1mexp
      exact Real.log_neg D0 (by linarith only [E0])
    · unfold log1mexp
      have h1 := Real.one_sub_inv_le_log_of_pos D0
      have e149 : (2 : ℝ) ^ (-149 : ℤ) = 2 * (1 / 2 ^ 150) := by
        rw [zpow_neg, show (2 : ℝ) ^ 150 = 2 ^ 149 * 2 from pow_succ 2 149]
        rw [show (149 : ℤ) = ((149 : ℕ) : ℤ) by norm_num, zpow_natCast]
        field_simp
      have h2 : -(2 : ℝ) ^ (-149 : ℤ) < 1 - (1 - Real.exp (F32.val x))⁻¹ := by
        have e : 1 - (1 - Real.exp (F32.val x))⁻¹ =
            -(Real.exp (F32.val x) / (1 - Real.exp (F32.val x))) := by
          have := D0.ne'
          field_simp
          ring
        rw [e, neg_lt_neg_iff, e149, div_lt_iff₀ D0]
        have k := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - Real.exp (F32.val x) by
          linarith only [E150, half]) (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 150) by positivity)
        have k' : 2 * (1 / 2 ^ 150) * (1 / 2) = (1 : ℝ) / 2 ^ 150 := by ring
        linarith only [k, k', E150]
      exact lt_of_lt_of_le h2 h1
  · exact F32.nanOr_nan _ _ x

/-- `log1mexpf_in`, with FMA or without. -/
def log1mexpfTry (f : Bool) : Mathri.TryIn where
  F := Mathri.Special.Exprel.log1mexpfIn
  onRun g := Spec32In LmDom log1mexp LmEnds g
  promise_iff g := by
    show Spec32In LmDom log1mexp LmEnds g.run ↔ Spec32In LmDom log1mexp LmEnds (g.runM .nearest)
    rw [g.runM_nearest]
  fn := log1mexpfAnyFn f
  anyMode m g hg := by
    show Spec32In LmDom log1mexp LmEnds (fun x =>
      if ExecFloat.Binary.isNaN ((log1mexpfAnyFn f).runM m x).1 then g x
      else (log1mexpfAnyFn f).runM m x)
    have key : ∀ x, ¬ (Fin32 x ∧ LmDom (F32.val x)) →
        (if ExecFloat.Binary.isNaN ((log1mexpfAnyFn f).runM m x).1
          then g x else (log1mexpfAnyFn f).runM m x) = g x := fun x hx => by
      rw [log1mexpfAny_runM]
      rcases lm_nanOr f m x with h | h
      · rw [ite_eq_left h]
      · exact absurd ⟨h.1, h.2.1⟩ hx
    obtain ⟨g1, g2, g3⟩ := hg
    have na : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
        ¬ (Fin32 x ∧ LmDom (F32.val x)) := fun _ h c => F32.nan_not_fin h c.1
    have pos : ∀ x : Binary32, 0 ≤ F32.val x → ¬ (Fin32 x ∧ LmDom (F32.val x)) :=
      fun x h c => absurd c.2 (not_lt.2 h)
    have ni : ¬ (Fin32 (inf32 : Binary32) ∧ LmDom (F32.val (inf32 : Binary32))) := fun c =>
      absurd c.1 (by unfold Fin32; decide +kernel)
    have nn : ¬ (Fin32 (ninf32 : Binary32) ∧ LmDom (F32.val (ninf32 : Binary32))) := fun c =>
      absurd c.1 (by unfold Fin32; decide +kernel)
    refine ⟨fun x hx hd => ?_, ⟨fun x h => ?_, fun x _ h => ?_, fun x _ h => ?_, ?_, ?_⟩,
      ⟨fun x h => ?_, fun x _ h => ?_, fun x _ h => ?_, ?_, ?_⟩⟩
    · dsimp only
      rw [log1mexpfAny_runM]
      split_ifs with hn
      · exact g1 x hx hd
      · rcases lm_nanOr f m x with h | h
        · exact absurd h hn
        · exact h.2.2
    · dsimp only; rw [key x (na x h)]; exact g2.1 x h
    · dsimp only; rw [key x (pos x h.le)]; exact g2.2.1 x ‹_› h
    · dsimp only; rw [key x (pos x h.ge)]; exact g2.2.2.1 x ‹_› h
    · dsimp only; rw [key _ ni]; exact g2.2.2.2.1
    · dsimp only; rw [key _ nn]; exact g2.2.2.2.2
    · dsimp only; rw [key x (na x h)]; exact g3.1 x h
    · dsimp only; rw [key x (pos x h.le)]; exact g3.2.1 x ‹_› h
    · dsimp only; rw [key x (pos x h.ge)]; exact g3.2.2.1 x ‹_› h
    · dsimp only; rw [key _ ni]; exact g3.2.2.2.1
    · dsimp only; rw [key _ nn]; exact g3.2.2.2.2
  theorem_ := if f then "Mathri.Special.Exprel.F32.IN.AnyMode.log1mexpfTry"
    else "Mathri.Special.Exprel.F32.IN.AnyMode.log1mexpfTryNoFma"

def log1mexpfTryFma : Mathri.TryIn := log1mexpfTry true
def log1mexpfTryNoFma : Mathri.TryIn := log1mexpfTry false

end Mathri.Special.Exprel.F32.IN.AnyMode
