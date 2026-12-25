/-
The faithful kernels of `x·log y` and `x·log(1 + y)` in binary64 (`Mathri.F64.XLog.dcoreIR`) with
their
arguments (`Mathri.Special.F64.XLogDdArg`), and their errors (`xl_spec`, `xl1_spec`).
-/
module

public import Mathri.Special.F64.XLogDdArg
import Mathri.Special.F64.XLogSpec
import Mathri.F64.Special
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (w1024 w1076 w2p52)

def tOfIR {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 y (.f64 0x4000000000000000)) (.sub64 y (.f64 wOne64)) y

/-- `lnY` on `[y]`; `nm` begins the names of its C functions. -/
def lnYIR (nm : String) : Exp [.f64] (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (nm ++ "_log") .dontCare
    (lnFarIR Log2.F64.Data.W Log2.F64.Dd.Data.Q)
    (.tcons (.ite (.lt64 (v# 0) (.f64 0x0010000000000000)) (.mul64 (v# 0) (.f64 w2p52)) (v# 0))
      (.tcons (.f64 0)
        (.tcons (.ite (.lt64 (v# 0) (.f64 0x0010000000000000)) (.f64 w1076) (.f64 w1024)) .tnil)))

/-- `t2s` of 1 and `y`, on `[y]`. -/
def onePlusIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "" (.add64 (.f64 wOne64) (v# 0))
  (.let_ "" (.sub64 (v# 0) (.f64 wOne64))
    (.tcons (v# 1) (.tcons (.add64 (.sub64 (.f64 wOne64) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2)
        (v# 0)))
      .tnil)))

/-- `lnY1` on `[y]`. -/
def lnY1IR (nm : String) : Exp [.f64] (.tup [.f64, .f64]) :=
  .unpack (.ite (.expect (.lt64 (v# 0) (.f64 0x4630000000000000)) true) onePlusIR
      (.tcons (v# 0) (.tcons (.f64 0) .tnil)))
    (.call (ps := [.f64, .f64, .f64]) (nm ++ "_log") .dontCare
      (lnFarIR Log2.F64.Data.W Log2.F64.Dd.Data.Q)
      (.tcons (v# 1) (.tcons (v# 0) (.tcons (.f64 w1024) .tnil))))

/-- `x·log y` on `[y, x]`. -/
def xlKerIR (nm : String) : Exp [.f64, .f64] .f64 :=
  .call (ps := [.f64, .f64, .f64]) (nm ++ "_core") .hot (dcoreIR nm (lnYIR nm))
    (.tcons (v# 1) (.tcons (tOfIR (v# 0)) (.tcons (v# 0) .tnil)))

/-- `x·log(1 + y)` on `[y, x]`. -/
def xl1KerIR (nm : String) : Exp [.f64, .f64] .f64 :=
  .call (ps := [.f64, .f64, .f64]) (nm ++ "_core") .hot (dcoreIR nm (lnY1IR nm))
    (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 0) .tnil)))

noncomputable def xlKer (x y : Binary64) : Binary64 := dcore x (tOf y) (lnY y)
noncomputable def xl1Ker (x y : Binary64) : Binary64 := dcore x y (lnY1 y)

attribute [local irreducible] lnFar lnFarIR ExecFloat.Binary.ofNatBits in
private theorem lnYIR_eval (nm : String) (pool : Nat → Binary32) (y : Binary64) :
    (lnYIR nm).evalP pool (.cons y .nil) = ((lnY y).1, (lnY y).2, ()) := by
  simp only [lnYIR, lnY, lnFarIR_eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, d64]
  split_ifs <;> rfl

attribute [local irreducible] lnFar lnFarIR ExecFloat.Binary.ofNatBits in
private theorem lnY1IR_eval (nm : String) (pool : Nat → Binary32) (y : Binary64) :
    (lnY1IR nm).evalP pool (.cons y .nil) = ((lnY1 y).1, (lnY1 y).2, ()) := by
  simp only [lnY1IR, lnY1, onePlusIR, t2s, Exp.evalP, Env.get, Env.pushT, List.reverseAux, d64]
  split_ifs <;> simp only [lnFarIR_eval]

attribute [local irreducible] dcore dcoreIR lnY lnYIR ExecFloat.Binary.ofNatBits in
theorem xlKerIR_eval (nm : String) (x y : Binary64) :
    (xlKerIR nm).eval (.cons y (.cons x .nil)) = xlKer x y := by
  simp only [xlKerIR, xlKer, tOfIR, tOf, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    dcoreIR_eval nm _ (lnYIR_eval nm _), d64]

attribute [local irreducible] dcore dcoreIR lnY1 lnY1IR ExecFloat.Binary.ofNatBits in
theorem xl1KerIR_eval (nm : String) (x y : Binary64) :
    (xl1KerIR nm).eval (.cons y (.cons x .nil)) = xl1Ker x y := by
  simp only [xl1KerIR, xl1Ker, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    dcoreIR_eval nm _ (lnY1IR_eval nm _)]

/-- **`x·log y` within one ulp**, for finite `x ≠ 0` and finite `y > 0`. -/
theorem xl_spec {x y : Binary64} (fx : Fin64 x) (hx : val x ≠ 0) (fy : Fin64 y) (hy : 0 < val y) :
    Close64 (xlKer x y) (val x * Real.log (val y)) 0 := by
  obtain ⟨ft, h1, h2⟩ := tOf_spec fy hy
  have := dcore_spec (T := val y - 1) (far := lnY y) fx hx ft h1 (fun h => by
    rw [add_sub_cancel]; exact lnY_spec fy hy (h2 h))
  rwa [add_sub_cancel] at this

/-- **`x·log(1 + y)` within one ulp**, for finite `x ≠ 0` and finite `y > -1`. -/
theorem xl1_spec {x y : Binary64} (fx : Fin64 x) (hx : val x ≠ 0) (fy : Fin64 y) (hy : -1 < val y) :
    Close64 (xl1Ker x y) (val x * Real.log (1 + val y)) 0 :=
  dcore_spec fx hx fy (fun _ => rfl) (fun h => lnY1_spec fy hy h)

/-- **The program around a faithful kernel is within one ulp.** -/
theorem krFn_spec (nm sfx : String) {lo pt : Nat} {qlo qpt : ℝ}
    (hlo : Fin64 (ExecFloat.Binary.ofNatBits lo : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits lo : Binary64) = qlo)
    (hpt : Fin64 (ExecFloat.Binary.ofNatBits pt : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits pt : Binary64) = qpt) (hlp : qlo < qpt)
    {kr : Exp [.f64, .f64] .f64} {f : Binary64 → Binary64 → Binary64}
    (hk : ∀ x y, kr.eval (.cons y (.cons x .nil)) = f x y) {g : ℝ → ℝ}
    (hf : ∀ {x y : Binary64}, Fin64 x → val x ≠ 0 → Fin64 y → qlo < val y →
      Close64 (f x y) (val x * g (val y)) 0)
    (name : String) : Spec64 g qlo qpt (krFn nm sfx lo pt kr name).run 0 := by
  rw [show (krFn nm sfx lo pt kr name).run = shell (ExecFloat.Binary.ofNatBits lo)
      (ExecFloat.Binary.ofNatBits pt) f from
    funext₂ fun x y => krFn_run nm sfx lo pt name x y (hk x y)]
  obtain ⟨flo, vlo⟩ := hlo
  obtain ⟨fpt, vpt⟩ := hpt
  have he := shell_ends flo fpt (by rw [vlo, vpt]; exact hlp) f
  rw [vlo, vpt] at he
  refine ⟨fun x y fx fy hy => ?_, he⟩
  by_cases h0 : val x = 0
  · rw [he.2.1 x y fx h0 (not_nan_of_fin fy), h0, zero_mul]
    refine .inl ⟨zero64_spec.1, ?_⟩
    rw [zero64_spec.2, sub_self, abs_zero]
    obtain ⟨c, -, hc, -⟩ := ulp_spec 0
    exact mul_nonneg (by positivity) (hc ▸ (two_zpow_pos c).le)
  · rw [shell_main _ fx h0 fy ((lt_iff flo fy).2 (by rw [vlo]; exact hy))]
    exact hf fx h0 fy hy

end Mathri.F64.XLog
