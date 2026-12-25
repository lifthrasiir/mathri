/-
`cpown` and `ccompoundn` in binary32: the binary64 ones, rounded (`pownFn32_spec`), but for
`cpown` at `n = 1`, which is its argument, a NaN too.
-/
module

public import Mathri.Complex.Pow.Spec
import Mathri.Complex.Pow.F32.Conv
import Mathri.Complex.Pow.F64.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Pown.F32

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val extF)
open Mathri.F32 (Fin32)
open Mathri.Complex.Pow
open Mathri.Complex.Pow.F32

/-- `g`, rounded, in the context `[n, y, x]`. -/
def viaE (g : Fn3NDI) : Exp [.u64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "the binary64 function, rounded") <|
  .unpack (names := ["re", "im"]) (.call (ps := [.f64, .f64, .u64]) (g.name ++ "_parts") .dontCare g.body
      (.tcons (.ext (v# 2)) (.tcons (.ext (v# 1)) (.tcons (v# 0) .tnil))) (params := ["x", "y", "n"]))
    (pairE (.rnd (v# 1)) (.rnd (v# 0)))

/-- `g` in binary32: `cpown` (`one = false`, where `n = 1` gives `z`) or `ccompoundn`. -/
def pownFn32 (name : String) (one : Bool) (g : Fn3NDI) : Fn3NI where
  name := name
  body := if one then viaE g
    else .note (.rem "n = 1: z itself, a NaN too") <|
      .ite (.expect (.eq (v# 0) (.word 1#64)) false) (pairE (v# 2) (v# 1)) (viaE g)

private theorem run_via {name : String} {one : Bool} {g : Fn3NDI} (x y : Binary32) {n : BitVec 64}
    (h : one = false → n ≠ 1) :
    (pownFn32 name one g).run x y n = rnd2 (g.run (extF x) (extF y) n) := by
  cases one
  · have hc : ¬ (Exp.expect (.eq (v# 0) (.word 1#64)) false : Exp [.u64, .f32, .f32] .bool).eval
        (.cons n (.cons y (.cons x .nil))) = true := fun k => h rfl (decide_eq_true_iff.1 k)
    exact congrArg (fun r : (Ty.tup [.f32, .f32]).denote => (r.1, r.2.1))
      (Pow.F64.ite_f (p := pairE (v# 2) (v# 1)) (q := viaE g) hc)
  · rfl

private theorem run_one {name : String} {g : Fn3NDI} (x y : Binary32) :
    (pownFn32 name false g).run x y 1 = (x, y) := rfl

/-- An exact result. -/
private theorem near_self {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) {e : ℝ} (he : 0 ≤ e) :
    NClose32 (x, y) ⟨F32.val x, F32.val y⟩ e := by
  have h0 := mul_nonneg he (ulp32_nonneg ‖(⟨F32.val x, F32.val y⟩ : ℂ)‖)
  exact ⟨.inl ⟨hx, by rw [sub_self, abs_zero]; exact h0⟩,
    .inl ⟨hy, by rw [sub_self, abs_zero]; exact h0⟩⟩

theorem pownFn32_spec (name : String) {one : Bool} {g : Fn3NDI} (h : CpownSpec64 one g.run 5) :
    CpownSpec32 one (pownFn32 name one g).run 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x y n hx hy hz hκ => ?_, fun x y => ?_, ?_, fun n n0 n1 => ⟨fun x y hx hy hu hv => ?_,
    fun x y hi => ?_, fun x y hN i1 i2 => ?_⟩⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    have := h1 _ _ n fx fy
    rw [vx, vy, ext_negz hy] at this
    have hk := powK_nonneg one (F32.val x) (F32.val y) (Log.isNegZero32 y) n.toInt
    by_cases k : one = false ∧ n = 1
    · obtain ⟨rfl, rfl⟩ := k
      rw [run_one, show ((BitVec.toInt 1 : ℤ) : ℂ) = 1 by simp,
        powV_one (by simpa [Log.off] using hz) (negz32 hy)]
      rw [show ((BitVec.toInt 1 : ℤ) : ℂ) = 1 by simp] at hk
      exact near_self hx hy (by positivity)
    · rw [run_via x y (fun a b => k ⟨a, b⟩)]; exact near32 hk (this hz hκ)
  · rw [run_via x y (fun _ => by decide), h2, rnd_one]
  · rintro rfl x y; exact run_one x y
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    rw [run_via x y n1]
    exact rnd_lim ((h4 n n0 n1).1 _ _ fx fy (by rw [vx]; exact hu) (vy.trans hv))
  · rw [run_via x y n1]
    exact rnd_lim ((h4 n n0 n1).2.1 _ _ (hi.imp ext_inf ext_inf))
  · rw [run_via x y n1]
    exact rnd_nan2 ((h4 n n0 n1).2.2 _ _ (hN.imp ext_nan ext_nan) (ext_not_inf i1) (ext_not_inf i2))

end Mathri.Complex.Pown.F32
