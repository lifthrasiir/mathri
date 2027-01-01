/-
What `mathri_powf_p0_f64`, `_p7`, `_p9`, `_p14` and `_p14_f64`, and those of `powrf`, try outside round-to-nearest with FMA: the
short kernels of `Mathri.Pow.F32.AnyMode.LiteKer` in place of the faithful one of `Mathri.Pow.F32.AnyMode.Clamp`, on the
same arguments and on `y = 0` and `|x| = 1`, where the result is exactly `1`. `p7` and `p9` take the logarithm of `p7`, the others that of `p14`. The kernel is short enough to run for a tiny or
a huge `y` too, without the shortcut `Mathri.Pow.F32.Any.Scalar.shortcut` of the faithful one.
-/
module

public import Mathri.Pow.F32.AnyMode.LiteEnd
public import Mathri.Pow.F32.AnyMode.Inst
public import Mathri.Pow.F32.ShortInst
import Mathri.Pow.F32.AnyMode.Poly
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.Shell
import Mathri.F32.Class
import Mathri.F64.Mode
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F32.Cmp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any.Lite

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Pow.F32.Fast Mathri.Pow.F32.Any FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- `t = y·log2 |x|` and the ending, on the arguments of the gate `g`. -/
def workIR (d : Tier) (T : List (BitVec 64)) : Exp [.f32, .f32] .f32 :=
  .let_ "yd" (.ext (v# 0))
  (.let_ "a" (.and (.bits (v# 2)) (.word 0x7fffffff#32))
  (Short.fkInSIR T
    (.note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
    .let_ "w2" (.mul64 (v# 1) (v# 1))
    (.let_ "t" (.mul64 (v# 6) (.fma64 (v# 0) (qIR d (v# 2) (v# 0)) (.fma64 (v# 2) (.f64 wC1) (v# 1)))) (endIR d)))))

def powIR (d : Tier) (g : Exp [.f32, .f32] .bool) (T : List (BitVec 64)) : Exp [.f32, .f32] .f32 :=
  .ite g (workIR d T) (.ofBits (.word 0x7fc00000#32))

/-- `t`. -/
def tV (d : Tier) (m : Mode) (T : List (BitVec 64)) (x y : Binary32) : Binary64 :=
  mul64M m (extF y) (gV d m (wM false m T x) (ktM m T x))

theorem workIR_evalM (d : Tier) (m : Mode) (T : List (BitVec 64)) {x y : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))
    (h2 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23) (fy : F32.Fin32 y) :
    (workIR d T).evalM m consts (.cons y (.cons x .nil)) = endV d m (tV d m T (ExecFloat.Binary.abs x) y) := by
  have ey : extM m y = extF y := extM_eq m fy
  unfold workIR
  change (Short.fkInSIR T _).evalM m consts (.cons (F32.wordOf x &&& 0x7fffffff#32)
    (.cons (extM m y) (.cons y (.cons x .nil))) : Env [.u32, .f64, .f32, .f32]) = _
  rw [Short.word_ax, ey, fkInSIR_evalM m consts T _ h1 h2]
  simp only [Exp.evalM, Env.get, endIR_evalM]
  rw [qIR_evalM]
  · rfl
  · rfl

/-- `t` against `y·log2 |x|`. -/
theorem tV_spec (d : Tier) (m : Mode) {x y : Binary32} (x1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (x2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (x4 : F32.val x ≠ 1) (fy : F32.Fin32 y) (y0 : F32.val y ≠ 0) :
    Fin64 (tV d m tab x y) ∧ |val (tV d m tab x y)| ≤ 2 ^ 200 ∧
      |val (tV d m tab x y) - F32.val y * Real.logb 2 (F32.val x)| ≤
        κt d * |F32.val y * Real.logb 2 (F32.val x)| := by
  have H := redM_spec false m tabOK x1 x2 x4
  obtain ⟨fg, eg⟩ := gV_spec d m H
  have L0 := H.L0
  have L1 := H.hL
  obtain ⟨fe, ve⟩ := ext_spec fy
  unfold tV
  change Fin64 (gV d m (wM false m tab x) (ktM m tab x)) at fg
  change |val (gV d m (wM false m tab x) (ktM m tab x)) - _| ≤ _ at eg
  generalize gV d m (wM false m tab x) (ktM m tab x) = g at *
  generalize Real.logb 2 (F32.val x) = L at *
  have yb : |F32.val y| ≤ 2 ^ 128 := by
    have := abs_le_128 fy
    norm_num at this ⊢; exact this
  have κ0 : 0 ≤ κg d ∧ κg d ≤ 1 := by cases d <;> constructor <;> norm_num [κg]
  have gb : |val g| ≤ 2 * |L| := by
    have := abs_le_of_sub eg
    have := mul_le_mul_of_nonneg_right κ0.2 (abs_nonneg L)
    linarith only [‹|val g| ≤ _›, this]
  have yg : |F32.val y * val g| ≤ 2 * |F32.val y * L| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left gb (abs_nonneg _)).trans (le_of_eq (by ring))
  have yL : |F32.val y * L| ≤ 2 ^ 128 * 128 := by
    rw [abs_mul]; exact mul_le_mul yb L1 (abs_nonneg _) (by positivity)
  obtain ⟨ft, et⟩ := mulM_err m fe fg (by
    rw [ve]
    have : (2 : ℝ) * (2 ^ 128 * 128) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [yg, yL, this])
  change Fin64 (mul64M m (extF y) g) at ft
  change |val (mul64M m (extF y) g) - _| ≤ _ at et
  rw [ve] at et
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num [u]
  rw [hu] at et
  have e9 := eta_small
  -- `|y·L|` is far above `η`
  have low : 1 / 2 ^ 200 ≤ |F32.val y * L| := by
    obtain ⟨-, b, -, -⟩ := F32.ulp_spec (F32.val y)
    have yl : (1 : ℝ) / 2 ^ 149 ≤ |F32.val y| := by
      obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val fy
      have n0 : n ≠ 0 := fun c => y0 (by rw [hv, c]; simp)
      rw [hv, abs_mul, abs_of_pos (two_zpow_pos e)]
      have a : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
      have c : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
      refine le_trans (le_of_eq (by norm_num)) (c.trans (le_mul_of_one_le_left (two_zpow_pos e).le a))
    rw [abs_mul]
    refine le_trans (by norm_num) (mul_le_mul yl L0 (by positivity) (abs_nonneg _))
  have e2 : |F32.val y * val g - F32.val y * L| ≤ κg d * |F32.val y * L| := by
    rw [← mul_sub, abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left eg (abs_nonneg _)).trans (le_of_eq (by ring))
  have t := abs_sub_le (val (mul64M m (extF y) g)) (F32.val y * val g) (F32.val y * L)
  have fin : |val (mul64M m (extF y) g) - F32.val y * L| ≤ κt d * |F32.val y * L| := by
    have k : κg d * |F32.val y * L| + 1 / 10 ^ 11 * |F32.val y * L| ≤ κt d * |F32.val y * L| := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      cases d <;> norm_num [κg, κt]
    have s : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200) := by norm_num
    linarith only [t, et, yg, e2, low, e9, k, s]
  refine ⟨ft, ?_, fin⟩
  have a := abs_le_of_sub fin
  have b : κt d * |F32.val y * L| ≤ 1 * |F32.val y * L| :=
    mul_le_mul_of_nonneg_right (by cases d <;> norm_num [κt]) (abs_nonneg _)
  have c : (2 : ℝ) * (2 ^ 128 * 128) ≤ 2 ^ 200 := by norm_num
  linarith only [a, b, yL, c]

/-! ## The exact results -/

private theorem end_zero (d : Tier) (m : Mode) {t : Binary64} (ft : Fin64 t) (h : val t = 0) : endV d m t = w32 pw32.one := by
  have hz : ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
    obtain ⟨-, -, hnz, -⟩ := val_word_sign t ft
    by_contra c; exact hnz c h
  have hb := toNatBits_lt64 t
  have e : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 0x8000000000000000 := by omega
  rw [← ExecFloat.Binary.ofNatBits_toNatBits t]
  rcases e with e | e <;> rw [e] <;> cases d <;> cases m <;> decide +kernel

private theorem g_one (d : Tier) (m : Mode) :
    Fin64 (gV d m (wM false m tab (w32 pw32.one)) (ktM m tab (w32 pw32.one))) ∧
      val (gV d m (wM false m tab (w32 pw32.one)) (ktM m tab (w32 pw32.one))) = 0 := by
  have h : ExecFloat.Binary.toNatBits (gV d m (wM false m tab (w32 pw32.one)) (ktM m tab (w32 pw32.one))) %
      2 ^ 63 = 0 := by cases d <;> cases m <;> decide +kernel
  generalize gV d m (wM false m tab (w32 pw32.one)) (ktM m tab (w32 pw32.one)) = g at h
  have f : Fin64 g := (fin_iff_word64 g).2 (by omega)
  refine ⟨f, ?_⟩
  by_contra c
  exact word_nonzero f c h

/-- For `y = 0` or `x = 1` the result is `1`. -/
private theorem one_spec (d : Tier) (m : Mode) {x y : Binary32} (x1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (x2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (fx : F32.Fin32 x) (fy : F32.Fin32 y)
    (h : F32.val y = 0 ∨ F32.val x = 1) : endV d m (tV d m tab x y) = w32 pw32.one := by
  have e1 : F32.val x = 1 → x = w32 pw32.one := fun c => by
    have := F32.word_cmp32 fx (c := 0x3f800000) (by norm_num)
    rw [c, abs_one, show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
    have w : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with g | g | g
      · exact absurd (this.1 g) (lt_irrefl _)
      · exact g
      · exact absurd (this.2.2 g) (lt_irrefl _)
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, show ExecFloat.Binary.toNatBits x = 0x3f800000 by omega]
    rfl
  have fg : Fin64 (gV d m (wM false m tab x) (ktM m tab x)) := by
    by_cases c : F32.val x = 1
    · rw [e1 c]; exact (g_one d m).1
    · exact (gV_spec d m (redM_spec false m tabOK x1 x2 c)).1
  obtain ⟨fe, ve⟩ := ext_spec fy
  have z : val (extF y) * val (gV d m (wM false m tab x) (ktM m tab x)) = 0 := by
    rcases h with c | c
    · rw [ve, c, zero_mul]
    · rw [e1 c, (g_one d m).2, mul_zero]
  obtain ⟨ft, vt⟩ := mulM_exact m fe fg (by rw [z, abs_zero]; positivity) (by rw [z]; exact onGrid_zero)
  exact end_zero d m ft (vt.trans z)

/-! ## The programs -/

def liteFn (d : Tier) (g : Exp [.f32, .f32] .bool) (name : String) : Fn2 := ⟨name, powIR d g tab⟩

/-- What a gate gives: a normal `|x|`, a finite `y`, even for a negative `x`. -/
def GateL (g : Exp [.f32, .f32] .bool) : Prop :=
  (∀ (m : Mode) (pool : Nat → Binary32) (x y : Binary32),
    g.evalM m pool (.cons y (.cons x .nil)) = g.evalP P0 (.cons y (.cons x .nil))) ∧
  ∀ x y : Binary32, g.evalP P0 (.cons y (.cons x .nil)) = true →
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 2 ^ 23 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) < 255 * 2 ^ 23 ∧ F32.Fin32 y ∧
      (F32.val x < 0 → ∃ n : ℤ, F32.val y = 2 * n)

theorem powfGc_ok : GateL Clamp.powfGc := by
  refine ⟨fun m pool x y => ?_, fun x y h => Clamp.powfGc_dom h⟩
  unfold Clamp.powfGc
  simp only [Exp.evalM, Exp.evalP]
  rfl

theorem powrfGc_ok : GateL Clamp.powrfGc ∧
    ∀ x y : Binary32, Clamp.powrfGc.evalP P0 (.cons y (.cons x .nil)) = true → 0 < F32.val x := by
  refine ⟨⟨fun m pool x y => ?_, fun x y h => ?_⟩, fun x y h => ?_⟩
  · unfold Clamp.powrfGc
    simp only [Exp.evalM, Exp.evalP]
    rfl
  · obtain ⟨x1, x2, fy⟩ := Clamp.powrfGc_dom h
    obtain ⟨fx, x0, -⟩ := word_pos x1 x2
    have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x := by
      rw [F32.toNatBits_abs32, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fx, x0.ne', by omega, by omega, fy, fun c => absurd c (not_lt.2 x0.le)⟩
  · obtain ⟨x1, x2, -⟩ := Clamp.powrfGc_dom h
    exact (word_pos x1 x2).2.1

/-- **What the program returns**: NaN off the gate, else a value within `2^p` ulp, and `1` where that is exact. -/
theorem lite_spec {g} (G : GateL g) (d : Tier) (name : String) (m : Mode) {x y : Binary32}
    (h : ExecFloat.Binary.isNaN ((liteFn d g name).runM m x y) = false) :
    g.evalP P0 (.cons y (.cons x .nil)) = true ∧
      Close32 ((liteFn d g name).runM m x y) (powR (F32.val x) (F32.val y)) (pL d) ∧
      (F32.val y = 0 ∨ ExecFloat.Binary.toNatBits x = pw32.one → (liteFn d g name).runM m x y = w32 pw32.one) := by
  have e : (liteFn d g name).runM m x y =
      if g.evalP P0 (.cons y (.cons x .nil)) = true then (workIR d tab).evalM m consts (.cons y (.cons x .nil))
      else nanF := by
    change (if g.evalM m consts (.cons y (.cons x .nil)) = true then _ else _) = _
    rw [G.1]; rfl
  rw [e] at h ⊢
  by_cases c : g.evalP P0 (.cons y (.cons x .nil)) = true
  swap
  · rw [ite_eq_right c, nanF_isNaN] at h; exact (Bool.false_ne_true h.symm).elim
  rw [ite_eq_left c]
  refine ⟨c, ?_⟩
  obtain ⟨fx, x0, x1, x2, fy, ev⟩ := G.2 x y c
  have fa := F32.abs_fin fx
  have va := F32.val_abs fx
  have P : powR (F32.val (ExecFloat.Binary.abs x)) (F32.val y) = powR (F32.val x) (F32.val y) := by
    rw [va]
    rcases lt_or_gt_of_ne x0 with c | c
    · obtain ⟨n, hn⟩ := ev c
      rw [show F32.val y = ((2 * n : ℤ) : ℝ) by rw [hn]; push_cast; ring, powR_int, powR_int,
        (even_two_mul n).zpow_abs]
    · rw [abs_of_pos c]
  have X0 : 0 < F32.val (ExecFloat.Binary.abs x) := by rw [va]; exact abs_pos.2 x0
  rw [workIR_evalM d m tab x1 x2 fy]
  by_cases one : F32.val y = 0 ∨ F32.val (ExecFloat.Binary.abs x) = 1
  · have o := one_spec d m x1 x2 fa fy one
    refine ⟨?_, fun _ => o⟩
    obtain ⟨f1, v1⟩ := of_toRat32' (v := w32 pw32.one) (q := 1) (by decide +kernel)
    have r1 : powR (F32.val x) (F32.val y) = 1 := by
      rw [← P, ← two_X X0]
      rcases one with c | c
      · rw [c, zero_mul, Real.rpow_zero]
      · rw [c, Real.logb_one, mul_zero, Real.rpow_zero]
    rw [o, r1]
    refine .inl ⟨f1, ?_⟩
    rw [v1, Rat.cast_one, sub_self, abs_zero]
    obtain ⟨_, -, u, -⟩ := F32.ulp_spec (1 : ℝ)
    rw [u]; positivity
  · rw [not_or] at one
    obtain ⟨ft, tb, et⟩ := tV_spec d m x1 x2 one.2 fy one.1
    have cl := endV_spec d m ft tb et
    rw [two_X X0, P] at cl
    refine ⟨cl, fun c => ?_⟩
    rcases c with c | c
    · exact absurd c one.1
    · refine absurd ?_ one.2
      have v1 := (of_toRat32' (v := w32 pw32.one) (q := 1) (by decide +kernel)).2
      rw [va, ← ExecFloat.Binary.ofNatBits_toNatBits x, c]
      change |F32.val (w32 pw32.one)| = 1
      rw [v1, Rat.cast_one, abs_one]

private theorem close_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
    exact hc ▸ (two_zpow_pos c).le
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  exact h.imp (fun ⟨a, b⟩ => ⟨a, b.trans hp⟩) fun ⟨a, b⟩ => ⟨a, b.trans_le (by linarith only [hp])⟩

/-- A `_pN` program of `powf` with the short program outside round-to-nearest. -/
def tryPowfL (d : Tier) (c : CertifiedPowf) (hp : pL d ≤ c.p) (name thm : String) : TryMode where
  F := Pow.powf
  onRun f _ a := match a with
    | .cr => PowSpec32CR fun x y => f (x, y)
    | .p n => PowSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowf c
  alt := liteFn d Clamp.powfGc name
  anyMode m _ := by
    change PowSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((liteFn d Clamp.powfGc name).runM m x y) = false
      then (liteFn d Clamp.powfGc name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, PowEnds.patchExact c.sound.2 nan_fin32 one_bits
      fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact close_mono (lite_spec powfGc_ok d name m h.2).2.1 hp
      · exact c.sound.1 x y hd
    · split_ifs with h
      · obtain ⟨g, -, o⟩ := lite_spec powfGc_ok d name m h.2
        obtain ⟨fx, x0, -, -, fy, ev⟩ := powfGc_ok.2 x y g
        exact .inr ⟨fx, x0, fy, fun c => by obtain ⟨n, hn⟩ := ev c; exact ⟨2 * n, by rw [hn]; push_cast; ring⟩, o⟩
      · exact .inl rfl
  theorem_ := thm

/-- A `_pN` program of `powrf` with the short program outside round-to-nearest. -/
def tryPowrfL (d : Tier) (c : CertifiedPowrf) (hp : pL d ≤ c.p) (name thm : String) : TryMode where
  F := Pow.powrf
  onRun f _ a := match a with
    | .cr => PowrSpec32CR fun x y => f (x, y)
    | .p n => PowrSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowrf c
  alt := liteFn d Clamp.powrfGc name
  anyMode m _ := by
    change PowrSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((liteFn d Clamp.powrfGc name).runM m x y) = false
      then (liteFn d Clamp.powrfGc name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, PowrEnds.patchExact c.sound.2 nan_fin32 one_bits
      fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact close_mono (lite_spec powrfGc_ok.1 d name m h.2).2.1 hp
      · exact c.sound.1 x y hd
    · split_ifs with h
      · obtain ⟨g, -, o⟩ := lite_spec powrfGc_ok.1 d name m h.2
        obtain ⟨fx, -, -, -, fy, -⟩ := powrfGc_ok.1.2 x y g
        exact .inr ⟨fx, powrfGc_ok.2 x y g, fy, o⟩
      · exact .inl rfl
  theorem_ := thm

/-! ## The instances -/

def powf_p0_f64 : TryMode := tryPowfL .p0 ShortInst.powf_p0_f64 (by decide) "mathri_powf_p0_f64_any"
  "Mathri.Pow.F32.Any.Lite.powf_p0_f64"
def powf_p7 : TryMode := tryPowfL .p7 ShortInst.powf_p7 (by decide) "mathri_powf_p7_any"
  "Mathri.Pow.F32.Any.Lite.powf_p7"
def powf_p9 : TryMode := tryPowfL .p7 P9.Inst.powf_p9 (by decide) "mathri_powf_p9_any"
  "Mathri.Pow.F32.Any.Lite.powf_p9"
def powf_p14 : TryMode := tryPowfL .p14 P14.Inst.powf_p14 (by decide) "mathri_powf_p14_any"
  "Mathri.Pow.F32.Any.Lite.powf_p14"
def powf_p14_f64 : TryMode := tryPowfL .p14 ShortInst.powf_p14_f64 (by decide) "mathri_powf_p14_f64_any"
  "Mathri.Pow.F32.Any.Lite.powf_p14_f64"

def powrf_p0_f64 : TryMode := tryPowrfL .p0 ShortInst.powrf_p0_f64 (by decide) "mathri_powrf_p0_f64_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p0_f64"
def powrf_p7 : TryMode := tryPowrfL .p7 ShortInst.powrf_p7 (by decide) "mathri_powrf_p7_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p7"
def powrf_p9 : TryMode := tryPowrfL .p7 P9.Inst.powrf_p9 (by decide) "mathri_powrf_p9_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p9"
def powrf_p14 : TryMode := tryPowrfL .p14 P14.Inst.powrf_p14 (by decide) "mathri_powrf_p14_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p14"
def powrf_p14_f64 : TryMode := tryPowrfL .p14 ShortInst.powrf_p14_f64 (by decide) "mathri_powrf_p14_f64_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p14_f64"

end Mathri.Pow.F32.Any.Lite
