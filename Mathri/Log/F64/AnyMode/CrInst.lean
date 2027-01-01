/-
`mathri_log_cr` outside round-to-nearest (`Mathri.AltDir64`): the fast path of every mode
(`Mathri.Log.lcrQFn`, printed as `mathri_log_cr_any`) on the tables of the round-to-nearest fast
path, with the width of its test doubled; NaN on every `x` that is not positive and normal.
-/
module

public import Mathri.Log.F64.AnyMode.CrQuick
public import Mathri.Log.F64.CR.FastData

@[expose] public section

namespace Mathri.Log.F64.AnyMode.CrInst

open Mathri.Log Mathri.F64 Mathri.Log.F64.CR

/-- The word of `2·cE`. -/
def wCE2 : Nat := FastData.P.cE + 0x0010000000000000

/-- The program. -/
def anyCr : Mathri.IR.Fn1D := lcrQFn false true FastData.P wCE2 "mathri_log_cr_any"

/-- `mathri_log_cr` in the directed modes on the positive normal `x`. -/
def logAltDir : AltDir64 where
  func := "log"
  F := .mk Real.log
  alt := anyCr
  lo := Log2.wMinN
  bound := 0x7ff0000000000000#64
  anyMode := fun m _ x _ _ _ => by
    have h := lcrQF_spec m (two := false) (e := true) FastData.all (fun _ => rfl) (by simp)
      (by simp) FastData.poly
      (cE2 := wCE2) (by decide +kernel) x
    rw [anyCr, lcrQFn_runM, Erased.out_mk]
    rwa [div_one] at h
  theorem_ := "Mathri.Log.F64.AnyMode.CrInst.logAltDir"

end Mathri.Log.F64.AnyMode.CrInst
