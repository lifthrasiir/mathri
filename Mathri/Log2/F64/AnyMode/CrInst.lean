/-
`mathri_log2_cr` outside round-to-nearest (`Mathri.AltDir64`): the fast path of every mode
(`Mathri.Log.lcrQFn`, printed as `mathri_log2_cr_any`) on the tables of the round-to-nearest fast
path, with the width of its test doubled; NaN on every `x` that is not positive and normal.
-/
module

public import Mathri.Log.F64.AnyMode.CrQuick
public import Mathri.Log2.F64.CR.FastData

@[expose] public section

namespace Mathri.Log2.F64.AnyMode.CrInst

open Mathri.Log Mathri.F64 Mathri.Log2.F64.CR

/-- The word of `2·cE`. -/
def wCE2 : Nat := FastData.P.cE + 0x0010000000000000

/-- The program. -/
def anyCr : Mathri.IR.Fn1D := lcrQFn true false FastData.P wCE2 "mathri_log2_cr_any"

/-- `mathri_log2_cr` in the directed modes on the positive normal `x`. -/
def log2AltDir : AltDir64 where
  func := "log2"
  F := .mk (Real.logb 2)
  alt := anyCr
  lo := Log2.wMinN
  bound := 0x7ff0000000000000#64
  anyMode := fun m _ x _ _ _ => by
    have h := lcrQF_spec m (two := true) (e := false) FastData.all (by simp) (fun _ => rfl)
      (fun _ => ⟨rfl, rfl⟩) FastData.poly
      (cE2 := wCE2) (by decide +kernel) x
    rw [anyCr, lcrQFn_runM, Erased.out_mk]
    exact h
  theorem_ := "Mathri.Log2.F64.AnyMode.CrInst.log2AltDir"

end Mathri.Log2.F64.AnyMode.CrInst
