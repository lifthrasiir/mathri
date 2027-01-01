/-
`mathri_log2f_p5`: the binary32 `log2f` within `2^5` ulp, one pass on 256 intervals with a quadratic
(`Mathri.Log.LT.ltFn`), with `mathri_log2f_p0` as the slow path, in every rounding
mode; `p5NoFma`, the same without FMA, in round-to-nearest. No axiom.
-/
module

public import Mathri.Log2.F32.P5.Data
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.P0.Gen

@[expose] public section

namespace Mathri.Log2.F32.P5.Gen

open Mathri.Log.LT Mathri.Log2

/-- The program with FMA. -/
def fn : Mathri.IR.Fn1 := ltFn true false Data.P F32.Inst.p0.fn "mathri_log2f_p5"

/-- **Within `2^5` ulp in every rounding mode**: printed without the guard (`Mathri.Registry.anyModes32`). -/
theorem any (m : Mathri.IR.Mode) : Log2Spec32 (fn.runM m) 5 :=
  ltFn_spec (fun h => absurd h Bool.false_ne_true) (fun h => absurd h.symm Bool.false_ne_true) Data.inst Data.one (l2qFnW_faithful F32.Inst.inst.tab F32.Inst.qinst _ m) _

/-- Within `2^5` ulp. -/
def p5 : CertifiedLog2f where
  fn := fn
  p := 5
  theorem_ := "Mathri.Log2.F32.P5.Gen.p5"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ any .nearest

/-- The program of the SPMD versions, which do without the test of `x = 1`: in round-to-nearest. -/
def p5V : CertifiedLog2f where
  fn := ltFn false false Data.P F32.Inst.p0.fn "mathri_log2f_p5"
  p := 5
  theorem_ := "Mathri.Log2.F32.P5.Gen.p5V"
  sound := by
    have h := ltFn_spec (m := .nearest) (o := false) (nf := false) (fun _ => rfl) (fun _ => rfl) Data.inst Data.one
      (g := F32.Inst.p0.fn) (l2qFnW_faithful F32.Inst.inst.tab F32.Inst.qinst _ .nearest) "mathri_log2f_p5"
    rwa [funext (Mathri.IR.Fn1.runM_nearest _)] at h

/-- Within `2^5` ulp, without FMA. -/
def p5NoFma : CertifiedLog2f where
  fn := ltFn false true Data.PN F32.P0.Gen.noFma.fn "mathri_log2f_p5"
  p := 5
  theorem_ := "Mathri.Log2.F32.P5.Gen.p5NoFma"
  sound := by
    have h := ltFn_spec (m := .nearest) (o := false) (nf := true) (fun _ => rfl) (fun _ => rfl) Data.instN Data.oneN (g := F32.P0.Gen.noFma.fn)
      ((funext F32.P0.Gen.noFma.fn.runM_nearest : F32.P0.Gen.noFma.fn.runM .nearest = F32.P0.Gen.noFma.fn.run) ▸ F32.P0.Gen.noFma.sound) "mathri_log2f_p5"
    rwa [funext (Mathri.IR.Fn1.runM_nearest _)] at h

end Mathri.Log2.F32.P5.Gen
