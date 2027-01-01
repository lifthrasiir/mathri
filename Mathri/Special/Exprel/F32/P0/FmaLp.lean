/-
`mathri_log1pmxf_p0` with FMA (`fmaFn`): `log1pmxf` within an ulp in every rounding mode, with no axiom, in binary64 in
the caller's mode. For a finite `x > -1`, `0 < |x| < 2^126`, the kernel of `Mathri.Special.Exprel.F32.P0.FmaKer`, both
of whose arms end in one polynomial, so that the choice of the arm is two selects, and the conversion of
`Mathri.Special.F32.NegRnd`. On the other `x` it calls the program without FMA, `Mathri.Special.Exprel.F32.P0.AnyLp`.
-/
module

public import Mathri.Special.Exprel.F32.P0.AnyLp
public import Mathri.Special.Exprel.F32.P0.FmaKer
public import Mathri.Special.F32.NegRnd
public import Mathri.Log.F64.CR.FastData
public import Mathri.IR.Cold
import Mathri.Special.Exprel.F32.P0.Spec
import Mathri.Log1p.F32.CR.Spec
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Interval
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Exprel.F32.P0.FmaLp

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel Mathri.Special.Logistic Mathri.Special.F32
open Mathri.Log.F64.CR.FastData (P)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The kernel on `[y, x]`, `y` the binary64 of `x`. -/
def kerIR : Exp [.f64, .f32] .f32 :=
  .let_ "u" (.add64 (.f64 wOne64) (v# 0))
  (lfFrontIR P
    -- [lo, s, kf, v, iw, kk, uu, ix, u, y, x]
    (.let_ "w0" (.add64 (.add64 (.sub64 (v# 1) (v# 9)) (v# 3)) (v# 0))
    -- [w0, lo, s, kf, v, …, y, x]
    (.note (.rem "\nlog(1 + x) - x = v^2*p(v) + w; for |x| < 2^-8, v = x and w = 0, since the terms would cancel.") <|
     .let_ "v" (.ite (.ult (.and (.bits (v# 11)) (.word 0x7fffffff#32)) (.word 0x3b800000#32)) (v# 10) (v# 4))
    -- [v, w0, lo, …, y, x]
    (.let_ "w" (.ite (.ult (.and (.bits (v# 12)) (.word 0x7fffffff#32)) (.word 0x3b800000#32)) (.f64 0) (v# 1))
    -- [w, v, …]
    (.let_ "v2" (.mul64 (v# 1) (v# 1))
    -- [v2, w, v, …]
    (.let_ "d" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 2) (.f64 wP3) (.f64 wP2))
        (.fma64 (v# 2) (.f64 wP1) (.f64 wP0))) (v# 1))
      negRndIR))))))

/-- The program. -/
def fmaFn : Fn1 := ⟨"mathri_log1pmxf_p0",
  .note (.rem "log(1 + x) - x in binary64 in the current mode, for finite x > -1, 0 < |x| < 2^126.") <|
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7e7fffff#32)) true)
    (.ite (.expect (.ult (.bits (v# 0)) (.word 0xbf800000#32)) true)
      (.let_ "y" (.ext (v# 0)) kerIR)
      (AnyLp.anyFn.cold "log1pmxf_rest" (v# 0)))
    (AnyLp.anyFn.cold "log1pmxf_rest" (v# 0))⟩

/-! ## The model -/

/-- `|x| < 2^-8`. -/
def Small (x : Binary32) : Prop := (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x3b800000#32).toNat

/-- The inputs of the kernel. -/
def Main (x : Binary32) : Prop :=
  ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7e7fffff#32).toNat ∧
    (F32.wordOf x).toNat < (0xbf800000#32).toNat

instance (x : Binary32) : Decidable (Small x) := by unfold Small; infer_instance
instance (x : Binary32) : Decidable (Main x) := by unfold Main; infer_instance

/-- The kernel in the mode `m`. -/
noncomputable def kerM (m : Mode) (x : Binary32) : Binary32 :=
  negRndM m (sumM m (if Small x then extM m x else lcrV m P (uM m (extM m x)))
    (if Small x then d64 0 else wM m P (extM m x)))

private theorem ite_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by rw [Exp.evalM]

private theorem kerIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary32) :
    kerIR.evalM m pool (.cons (extM m x) (.cons x .nil)) = kerM m x := by
  unfold kerIR
  simp only [Exp.evalM, Env.get, lcrFront_evalM, negRndIR_evalM, decide_eq_true_eq]
  rfl

theorem fmaFn_runM (m : Mode) (x : Binary32) :
    fmaFn.runM m x = if Main x then kerM m x else AnyLp.anyFn.runM m x := by
  unfold fmaFn Fn1.runM
  dsimp only
  generalize hp : (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = pool
  have c : (AnyLp.anyFn.cold "log1pmxf_rest" (v# 0) : Exp [.f32] .f32).evalM m pool (.cons x .nil) =
      AnyLp.anyFn.body.evalM m pool (.cons x .nil) := by
    unfold Fn1.cold; simp only [Exp.evalM, Env.pushT, Env.get]; rfl
  have k : (Exp.let_ "y" (.ext (v# 0)) kerIR : Exp [.f32] .f32).evalM m pool (.cons x .nil) = kerM m x := by
    rw [Exp.evalM]; exact kerIR_evalM m pool x
  rw [Exp.evalM, ite_evalM, ite_evalM, c, k]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases h1 : ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7e7fffff#32).toNat
  · by_cases h2 : (F32.wordOf x).toNat < (0xbf800000#32).toNat
    · rw [show (if Main x then kerM m x else _) = kerM m x from ite_eq_left ⟨h1, h2⟩]
      exact (ite_eq_left h1).trans (ite_eq_left h2)
    · rw [show (if Main x then kerM m x else AnyLp.anyFn.body.evalM m pool (.cons x .nil)) = _ from
        ite_eq_right fun h => h2 h.2]
      exact (ite_eq_left h1).trans (ite_eq_right h2)
  · rw [show (if Main x then kerM m x else AnyLp.anyFn.body.evalM m pool (.cons x .nil)) = _ from
      ite_eq_right fun h => h1 h.1]
    exact ite_eq_right h1

/-! ## The inputs -/

/-- `|x|` against a word. -/
private theorem cmp {x : Binary32} (hx : F32.Fin32 x) (c : ℕ) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < F32.wordVal c) ∧
      (c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → F32.wordVal c ≤ |F32.val x|) := by
  have e : |F32.val x| = F32.wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    rw [← F32.val_abs hx, F32.val_eq_wordVal (F32.abs_fin hx), F32.toNatBits_abs32]
    rw [F32.toNatBits_abs32]; omega
  rw [e]
  refine ⟨F32.wordVal_lt, fun h => ?_⟩
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (F32.wordVal_lt h).le

private theorem wv {E : ℕ} {r : ℝ} (hE : 1 ≤ E) (h : (2 : ℝ) ^ ((E : ℤ) - 127) = r) : F32.wordVal (E * 2 ^ 23) = r := by
  unfold F32.wordVal F32.wordAbs32
  rw [ite_eq_right (by omega), Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), ← h]
  push_cast
  rw [show (8388608 : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

private theorem main_spec {x : Binary32} (h : Main x) : F32.Fin32 x ∧ -1 < F32.val x ∧ F32.val x ≠ 0 ∧
    |F32.val x| ≤ 2 ^ 126 ∧ (Small x → |F32.val x| ≤ 1 / 2 ^ 8) ∧ (¬ Small x → 1 / 2 ^ 8 ≤ |F32.val x|) := by
  obtain ⟨h1, h2⟩ := h
  have hw := F32.bits32_lt x
  have ea := F32.ax_toNat x
  rw [BitVec.toNat_sub, ea, show (1#32).toNat = 1 from rfl, show (0x7e7fffff#32).toNat = 0x7e7fffff from rfl] at h1
  rw [F32.wordOf_toNat, show (0xbf800000#32).toNat = 0xbf800000 from rfl] at h2
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  obtain ⟨s1, -, s3, -⟩ := F32.val_word_sign x hx
  refine ⟨hx, ?_, s3 (by omega), ?_, fun k => ?_, fun k => ?_⟩
  · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with s | s
    · exact lt_of_lt_of_le (by norm_num) (s1 s)
    · have := (cmp hx (127 * 2 ^ 23)).1 (by omega)
      rw [wv (r := 1) (by norm_num) (by norm_num)] at this
      exact (abs_lt.1 this).1
  · have := (cmp hx (253 * 2 ^ 23)).1 (by omega)
    rw [wv (r := 2 ^ 126) (by norm_num) (by norm_num)] at this
    exact this.le
  · unfold Small at k
    rw [ea, show (0x3b800000#32).toNat = 119 * 2 ^ 23 from rfl] at k
    have := (cmp hx _).1 k
    rw [wv (r := 1 / 2 ^ 8) (by norm_num) (by norm_num)] at this
    exact this.le
  · unfold Small at k
    rw [ea, show (0x3b800000#32).toNat = 119 * 2 ^ 23 from rfl] at k
    have := (cmp hx _).2 (not_lt.1 k)
    rwa [wv (r := 1 / 2 ^ 8) (by norm_num) (by norm_num)] at this

/-- **The kernel within an ulp.** -/
private theorem ker_spec (m : Mode) {x : Binary32} (h : Main x) :
    F32.Fin32 (kerM m x) ∧ |F32.val (kerM m x) - log1pmx (F32.val x)| ≤ F32.ulp (log1pmx (F32.val x)) := by
  obtain ⟨hx, h1, h0, hb, hs, hg⟩ := main_spec h
  obtain ⟨yf, yv⟩ := extM_spec m hx
  have lo := (val_bounds hx).2 h0
  have ge := log1pmx_ge h1
  set v := F32.val x
  have v0 := abs_nonneg v
  -- the sign and the size of the result
  have pos : 1 / 2 ^ 500 ≤ -log1pmx v := by
    refine le_trans ?_ ge
    rw [le_div_iff₀ (by positivity), ← sq_abs]
    have k1 : (1 : ℝ) / 2 ^ 500 * (4 * (1 + |v|)) ≤ 1 / 2 ^ 500 * (4 * (1 + 2 ^ 126)) := by gcongr
    have k2 := pow_le_pow_left₀ (by positivity) lo 2
    have k3 : (1 : ℝ) / 2 ^ 500 * (4 * (1 + 2 ^ 126)) ≤ 1 / 2 ^ 300 := by
      rw [show (2 : ℝ) ^ 500 = 2 ^ 200 * 2 ^ 300 by norm_num, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (4 : ℝ) * (1 + 2 ^ 126) ≤ 2 ^ 200 := by norm_num
      nlinarith only [this, show (0 : ℝ) < 2 ^ 300 by positivity]
    have k4 : (1 : ℝ) / 2 ^ 300 ≤ (1 / 2 ^ 149) ^ 2 := by norm_num
    exact (k1.trans k3).trans (k4.trans k2)
  have neg : log1pmx v < 0 := by
    have : (0 : ℝ) < 1 / 2 ^ 500 := by positivity
    linarith only [pos, this]
  have up : |log1pmx v| ≤ 2 ^ 126 + 2 ^ 26 := by
    have a := Mathri.Log1p.lp_abs_le hx h1
    have b := abs_sub (Real.log (1 + v)) v
    rw [show Real.log (1 + v) - v = log1pmx v from rfl] at b
    linarith only [a, b, hb]
  have key : Fin64 (sumM m (if Small x then extM m x else lcrV m P (uM m (extM m x)))
        (if Small x then d64 0 else wM m P (extM m x))) ∧
      |val (sumM m (if Small x then extM m x else lcrV m P (uM m (extM m x)))
        (if Small x then d64 0 else wM m P (extM m x))) - log1pmx v| ≤ 1 / 2 ^ 27 * |log1pmx v| := by
    by_cases k : Small x
    · simp only [ite_eq_left k]
      have := small_spec m yf (by rw [yv]; exact lo) (by rw [yv]; exact hs k)
      rwa [yv] at this
    · simp only [ite_eq_right k]
      have := big_spec m Mathri.Log.F64.CR.FastData.all yf (by rw [yv]; exact h1) (by rw [yv]; exact hg k)
        (by rw [yv]; exact hb.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      rwa [yv] at this
  exact negRnd_faithful m key.1 neg (by rw [abs_of_neg neg]; exact pos) up key.2

/-- **`log1pmxf` within an ulp** in every mode. -/
theorem fmaFn_spec (m : Mode) : Spec32 LpDom log1pmx LpEnds (fmaFn.runM m) 0 := by
  have h := AnyLp.anyFn_spec m
  have out : ∀ x : Binary32, ¬ Main x → fmaFn.runM m x = AnyLp.anyFn.runM m x := fun x hx => by
    rw [fmaFn_runM, ite_eq_right hx]
  obtain ⟨h1, e1, e2, e3, e4, e5, e6⟩ := h
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, fun x hx k => ?_, fun x hx k => ?_, fun x hx k => ?_, ?_, ?_⟩
  · by_cases k : Main x
    · rw [fmaFn_runM, ite_eq_left k, zpow_zero, one_mul]; exact ker_spec m k
    · rw [out x k]; exact h1 x hx hd
  · rw [out x fun k => F32.nan_not_fin hx (main_spec k).1]; exact e1 x hx
  · rw [out x fun c => by have := (main_spec c).2.1; linarith only [this, k]]; exact e2 x hx k
  · rw [out x fun c => by have := (main_spec c).2.1; linarith only [this, k]]; exact e3 x hx k
  · rw [out x fun c => (main_spec c).2.2.1 k]; exact e4 x hx k
  · rw [out _ (by decide +kernel)]; exact e5
  · rw [out _ (by decide +kernel)]; exact e6

/-! ## The registrations -/

def certified : Certified32 LpDom log1pmx LpEnds where
  fn := fmaFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.FmaLp.certified"
  sound := (funext fmaFn.runM_nearest : fmaFn.runM .nearest = fmaFn.run) ▸ fmaFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := log1pmxf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 LpDom log1pmx LpEnds f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLog1pmxf certified
  anyMode := fmaFn_spec
  theorem_ := "Mathri.Special.Exprel.F32.P0.FmaLp.fmaFn_spec"

end Mathri.Special.Exprel.F32.P0.FmaLp
