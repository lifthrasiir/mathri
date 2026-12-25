/-
The binary64 correctly rounded `asinh`, `acosh` and `atanh` with a fast path, as MathriIR programs of
one shape (`fsFn`): on the inputs of a test on the word of `x`, the argument `X + T` of the function,
`log(X + T)` with its rounding test (`Mathri.Log.F64.CR.FastDDFn`), and what the function does with it (a
sign, a halving); where the rounding test fails, and on every other input, the program `g`, called as a
cold function: the correctly rounded function without a fast path. The programs need FMA.

`fsLog_spec`: the kernel on an argument `FsArg X T Z` gives `RN(log Z)`, for `|log Z| ≥ 2^-27`.
-/
module

public import Mathri.Asinh.F64.CR.FastSum
public import Mathri.Log.F64.CR.FastDDFn
public import Mathri.Log.F64.CR.FastDDData

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of the kernel. -/
abbrev fsP : LFWords := Mathri.Log.F64.CR.FastDDData.D3

/-- The context of what follows the kernel: `[e, l, v2, h, a, t, s, v, d, lo, s, kf, v, iw, kk, u, ix, X, T, x]`. -/
abbrev FsCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
  .u64, .u64, .u64, .u64, .f64, .f64, .f64]

/-- The program: `dom` the test on `x`, `arg` the tuple `(T, X)`, `fin` what follows the kernel. -/
def fsFn (dom : Exp [.f64] .bool) (arg : Exp [.f64] (.tup [.f64, .f64])) (fin : Exp FsCtx .f64)
    (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .ite (.expect dom true) (.unpack (names := ["T", "X"]) arg (lfDDIR fsP (g.cold cold
    (v# 19)) fin))
    (g.cold cold (v# 0))⟩

theorem fsFn_run {dom : Exp [.f64] .bool} {arg : Exp [.f64] (.tup [.f64, .f64])} {fin : Exp FsCtx .f64}
    {D : Bool} {X T : Binary64} {f : Binary64 → Binary64} (x : Binary64) (g : Fn1D) (cold name : String)
    (hd : dom.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = D)
    (ha : arg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (T, X, ()))
    (hf : ∀ e l v2 h a t s v d lo s' kf v' iw kk u ix, fin.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons e (.cons l (.cons v2 (.cons h (.cons a (.cons t (.cons s (.cons v (.cons d (.cons lo
      (.cons s' (.cons kf (.cons v' (.cons iw (.cons kk (.cons u (.cons ix (.cons X (.cons T
      (.cons x .nil)))))))))))))))))))) = f (h + l)) :
    (fsFn dom arg fin g cold name).run x = if D = true then lfDD fsP X T f (g.run x) else g.run x := by
  have hc := Fn1D.cold_eval g cold (v# 0) (.cons x .nil)
  have hk := lfDDIR_eval fsP (Γ := [.f64]) (slow := g.cold cold (v# 19)) (fin := fin) (w := g.run x) (f := f)
    X T (.cons x .nil) (fun w => ExecFloat.Binary.ofNatBits w)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [Fn1D.cold_eval]; simp only [Exp.evalP, Env.get]) hf
  have hu : (Exp.unpack (names := ["T", "X"]) arg (lfDDIR fsP (g.cold cold (v# 19)) fin)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = lfDD fsP X T f (g.run x) := by
    simp only [Exp.evalP, ha]; exact hk
  unfold fsFn Fn1D.run Exp.eval
  rw [Exp.evalP, Exp.evalP, hd, hc, hu]
  simp only [Exp.evalP, Env.get]
  rfl

/-- **The kernel on an argument** of `log Z`. -/
theorem fsLog_spec {X T : Binary64} {Z : ℝ} (h : FsArg X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|)
    (ht : ¬ 0 < (lfOut fsP (lfV fsP X) (lfS fsP X) (lfV fsP X) (lfDA fsP X T)).2.toNat) :
    Fin64 (lfOut fsP (lfV fsP X) (lfS fsP X) (lfV fsP X) (lfDA fsP X T)).1 ∧
      val (lfOut fsP (lfV fsP X) (lfS fsP X) (lfV fsP X) (lfDA fsP X T)).1 =
        Model.roundAt fmt (Real.log Z) := by
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -60)
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at h2
    exact h2.trans h.h0
  have h1 : val X ≤ 2 ^ (1020 : ℤ) :=
    h.h1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  exact lfDD_spec Mathri.Log.F64.CR.FastDDData.tab3 Mathri.Log.F64.CR.FastDDData.poly3 le_rfl h.fX h.fT h0 h1
    (by have := h.hT; push_cast; exact this) hY
    ((fsArg_log h hZ0).trans (by linarith only [hY])) ht

/-- The whole result, from the kernel's and the slow path's. -/
theorem fsDD_of {X T slow : Binary64} {f : Binary64 → Binary64} {Z R : ℝ} (h : FsArg X T Z)
    (hZ0 : 0 < Z) (hY : 1 / 2 ^ 27 ≤ |Real.log Z|)
    (hf : ∀ y : Binary64, Fin64 y → val y = Model.roundAt fmt (Real.log Z) →
      Fin64 (f y) ∧ val (f y) = Model.roundAt fmt R)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt R) :
    Fin64 (lfDD fsP X T f slow) ∧ val (lfDD fsP X T f slow) = Model.roundAt fmt R := by
  unfold lfDD lfEndF
  split_ifs with hx
  · exact hs
  · obtain ⟨k1, k2⟩ := fsLog_spec h hZ0 hY hx
    exact hf _ k1 k2

end Mathri.Asinh
