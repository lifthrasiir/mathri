/-
`mathri_entr_p0`: the binary64 `entr` within one ulp, with no axiom (`Mathri.F64.XLog.xl_spec`): the
kernel of
`mathri_xlogy_p0` at `(-x, x)`. No FMA is used, so both builds run it.
-/
module

public import Mathri.Special.Entr.F64.Shell
public import Mathri.Special.F64.XLogDdFn

@[expose] public section

namespace Mathri.Special.Entr.F64.P0

open Mathri.IR Mathri.Special.Entr Mathri.F64 Mathri.F64.XLog FloatLib.Floats

/-- `(-x)·log(x)` on `[x]`. -/
def kerIR : Exp [.f64] .f64 :=
  .call (ps := [.f64, .f64]) "entr_dd_xlogy" .hot (xlKerIR "entr_dd")
    (.tcons (.neg64 (v# 0)) (.tcons (v# 0) .tnil))

private theorem kerIR_eval (x : Binary64) : kerIR.eval (.cons x .nil) = xlKer (-x) x := by
  rw [← xlKerIR_eval "entr_dd"]; rfl

/-- **The program is within one ulp.** -/
theorem entr_spec (name : String) : EntrSpec64 (krFn "_dd" kerIR name).run 0 := by
  rw [show (krFn "_dd" kerIR name).run = shell (fun x => xlKer (-x) x) from
    funext fun x => krFn_run "_dd" name x (kerIR_eval x)]
  refine ⟨fun x fx hx => ?_, shell_ends _⟩
  unfold shell
  rw [ite_eq_left (decide_eq_true ((main_iff' x).2 ⟨fx, hx⟩))]
  have := xl_spec (neg_fin fx) (by rw [val_neg fx]; linarith only [hx]) fx hx
  rwa [val_neg fx, neg_mul] at this

namespace Gen

/-- With and without FMA. -/
def certified : CertifiedEntr where
  fn := krFn "_dd" kerIR "mathri_entr_p0"
  p := 0
  theorem_ := "Mathri.Special.Entr.F64.P0.Gen.certified"
  sound := entr_spec _

end Gen

end Mathri.Special.Entr.F64.P0
