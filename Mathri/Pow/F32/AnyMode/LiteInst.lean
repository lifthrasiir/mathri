/-
What `mathri_powf_p7`, `_p9`, `_p14` and `_p14_f64`, and those of `powrf`, try outside round-to-nearest with FMA: the
short kernels of `Mathri.Pow.F32.AnyMode.LiteKer` in place of the faithful one of `Mathri.Pow.F32.AnyMode.Clamp`, on the same
gates. `p7` and `p9` take the logarithm of `p7`, the others that of `p14`. The kernel is short enough to run for a tiny or
a huge `y` too, without the shortcut `Mathri.Pow.F32.Any.Scalar.shortcut` of the faithful one.
-/
module

public import Mathri.Pow.F32.AnyMode.LiteEnd
public import Mathri.Pow.F32.AnyMode.Inst
import Mathri.Pow.F32.AnyMode.Poly
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.ClampFns
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.Shell
import Mathri.F32.Class
import Mathri.F64.Mode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any.Lite

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Pow.F32.Fast Mathri.Pow.F32.Any FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- `t = y·log2 |x|` and the ending, on the arguments of the gate `g`. -/
def workIR (d : Bool) (T : List (BitVec 64)) : Exp [.f32, .f32] .f32 :=
  .let_ "yd" (.ext (v# 0))
  (.let_ "ax" (.ofBits (.and (.bits (v# 2)) (.word 0x7fffffff#32)))
  (fkInIR false T
    (.note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
    .let_ "w2" (.mul64 (v# 1) (v# 1))
    (.let_ "t" (.mul64 (v# 7) (.fma64 (v# 0) (qIR d (v# 2)) (.fma64 (v# 2) (.f64 wC1) (v# 1)))) endIR))))

def powIR (d : Bool) (g : Exp [.f32, .f32] .bool) (T : List (BitVec 64)) : Exp [.f32, .f32] .f32 :=
  .ite g (workIR d T) (.ofBits (.word 0x7fc00000#32))

/-- `t`. -/
def tV (d : Bool) (m : Mode) (T : List (BitVec 64)) (x y : Binary32) : Binary64 :=
  mul64M m (extF y) (gV d m (wM false m T x) (ktM m T x))

theorem workIR_evalM (d : Bool) (m : Mode) (T : List (BitVec 64)) {x y : Binary32} (fx : F32.Fin32 x)
    (fy : F32.Fin32 y) :
    (workIR d T).evalM m consts (.cons y (.cons x .nil)) = endV m (tV d m T (ExecFloat.Binary.abs x) y) := by
  have fa : F32.Fin32 (ExecFloat.Binary.abs x) := F32.abs_fin fx
  obtain ⟨j, u, ix, e1⟩ := fkInIR_evalM (Γ := [.f64, .f32, .f32]) (τ := .f32) false m consts T
    (.note (.rem "t = y*(kt + log2(1 + w)) = y*log2|x|") <|
      .let_ "w2" (.mul64 (v# 1) (v# 1))
      (.let_ "t" (.mul64 (v# 7) (.fma64 (v# 0) (qIR d (v# 2)) (.fma64 (v# 2) (.f64 wC1) (v# 1)))) endIR))
    fa (.cons (extF y) (.cons y (.cons x .nil)))
  have ey : extM m y = extF y := extM_eq m fy
  have ea : (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.abs x := ofW32_ax x
  unfold extM at ey
  unfold workIR
  simp only [Exp.evalM, Env.get]
  rw [ey, ea]
  refine e1.trans ?_
  simp only [Exp.evalM, Env.get, endIR_evalM, qIR_evalM]
  rfl

/-- `t` against `y·log2 |x|`. -/
theorem tV_spec (d : Bool) (m : Mode) {x y : Binary32} (h : powfG'.evalP P0 (.cons y (.cons x .nil)) = true) :
    Fin64 (tV d m tab x y) ∧ |val (tV d m tab x y)| ≤ 2 ^ 200 ∧
      |val (tV d m tab x y) - F32.val y * Real.logb 2 (F32.val x)| ≤
        κt d * |F32.val y * Real.logb 2 (F32.val x)| := by
  obtain ⟨x1, x2, -, x4, fy, y0⟩ := powfG'_dom h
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
  have κ0 : 0 ≤ κg d ∧ κg d ≤ 1 := by unfold κg; split_ifs <;> constructor <;> norm_num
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
      unfold κg κt; cases d <;> norm_num
    have s : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 200) := by norm_num
    linarith only [t, et, yg, e2, low, e9, k, s]
  refine ⟨ft, ?_, fin⟩
  have a := abs_le_of_sub fin
  have b : κt d * |F32.val y * L| ≤ 1 * |F32.val y * L| :=
    mul_le_mul_of_nonneg_right (by unfold κt; split_ifs <;> norm_num) (abs_nonneg _)
  have c : (2 : ℝ) * (2 ^ 128 * 128) ≤ 2 ^ 200 := by norm_num
  linarith only [a, b, yL, c]

/-- The program. -/
def liteFn (d : Bool) (g : Exp [.f32, .f32] .bool) (name : String) : Fn2 := ⟨name, powIR d g tab⟩

/-- **What the program returns**: NaN off the gate, else a value within `2^p` ulp. -/
theorem lite_spec {g} (G : GateOK g) (d : Bool) (name : String) (m : Mode) {x y : Binary32}
    (h : ExecFloat.Binary.isNaN ((liteFn d g name).runM m x y) = false) :
    g.evalP P0 (.cons y (.cons x .nil)) = true ∧
      Close32 ((liteFn d g name).runM m x y) (powR (F32.val x) (F32.val y)) (pL d) := by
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
  obtain ⟨hg, fx, -, fy, -, -, -, P⟩ := gate_facts G c
  obtain ⟨ft, tb, et⟩ := tV_spec d m hg
  have cl := endV_spec d m ft tb et
  rw [two_X (powfG'_ends hg).2.1, P] at cl
  rw [workIR_evalM d m tab fx fy]
  exact cl

private theorem close_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) : Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
    exact hc ▸ (two_zpow_pos c).le
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  exact h.imp (fun ⟨a, b⟩ => ⟨a, b.trans hp⟩) fun ⟨a, b⟩ => ⟨a, b.trans_le (by linarith only [hp])⟩

/-- A `_pN` program of `powf` with the short program outside round-to-nearest. -/
def tryPowfL (d : Bool) (c : CertifiedPowf) (hp : pL d ≤ c.p) (name thm : String) : TryMode where
  F := Pow.powf
  onRun f _ a := match a with
    | .cr => PowSpec32CR fun x y => f (x, y)
    | .p n => PowSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowf c
  alt := liteFn d powfCG name
  anyMode m _ := by
    change PowSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((liteFn d powfCG name).runM m x y) = false
      then (liteFn d powfCG name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, PowEnds.patchExact c.sound.2 nan_fin32 one_bits
      fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact close_mono (lite_spec powfCG_ok d name m h.2).2 hp
      · exact c.sound.1 x y hd
    · split_ifs with h
      · obtain ⟨-, fx, x0, fy, y0, one, ev, -⟩ := gate_facts powfCG_ok (lite_spec powfCG_ok d name m h.2).1
        exact .inr ⟨fx, x0, fy, ev, fun c => (c.elim y0 one).elim⟩
      · exact .inl rfl
  theorem_ := thm

/-- A `_pN` program of `powrf` with the short program outside round-to-nearest. -/
def tryPowrfL (d : Bool) (c : CertifiedPowrf) (hp : pL d ≤ c.p) (name thm : String) : TryMode where
  F := Pow.powrf
  onRun f _ a := match a with
    | .cr => PowrSpec32CR fun x y => f (x, y)
    | .p n => PowrSpec32 (fun x y => f (x, y)) n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofPowrf c
  alt := liteFn d powfG' name
  anyMode m _ := by
    change PowrSpec32 (fun x y => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((liteFn d powfG' name).runM m x y) = false
      then (liteFn d powfG' name).runM m x y else c.fn.run x y) c.p
    refine ⟨fun x y hd => ?_, powrEnds_patch c.sound.2 fun x y => ?_⟩
    · dsimp only
      split_ifs with h
      · exact close_mono (lite_spec powrfCG_ok d name m h.2).2 hp
      · exact c.sound.1 x y hd
    · split_ifs with h
      · exact .inr (lite_spec powrfCG_ok d name m h.2).1
      · exact .inl rfl
  theorem_ := thm

/-! ## The instances -/

def powf_p7 : TryMode := tryPowfL true ClampInst.powf_p7 (by decide) "mathri_powf_p7_any"
  "Mathri.Pow.F32.Any.Lite.powf_p7"
def powf_p9 : TryMode := tryPowfL true P9.Inst.powf_p9 (by decide) "mathri_powf_p9_any"
  "Mathri.Pow.F32.Any.Lite.powf_p9"
def powf_p14 : TryMode := tryPowfL false P14.Inst.powf_p14 (by decide) "mathri_powf_p14_any"
  "Mathri.Pow.F32.Any.Lite.powf_p14"
def powf_p14_f64 : TryMode := tryPowfL false ClampInst.powf_p14_f64 (by decide) "mathri_powf_p14_f64_any"
  "Mathri.Pow.F32.Any.Lite.powf_p14_f64"

def powrf_p7 : TryMode := tryPowrfL true ClampInst.powrf_p7 (by decide) "mathri_powrf_p7_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p7"
def powrf_p9 : TryMode := tryPowrfL true P9.Inst.powrf_p9 (by decide) "mathri_powrf_p9_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p9"
def powrf_p14 : TryMode := tryPowrfL false P14.Inst.powrf_p14 (by decide) "mathri_powrf_p14_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p14"
def powrf_p14_f64 : TryMode := tryPowrfL false ClampInst.powrf_p14_f64 (by decide) "mathri_powrf_p14_f64_any"
  "Mathri.Pow.F32.Any.Lite.powrf_p14_f64"

end Mathri.Pow.F32.Any.Lite
