/-
`mathri_logit_p2` outside round-to-nearest (`Mathri.AltMode64`): its own program in the caller's mode, on every
input.
-/
module

public import Mathri.Special.Logistic.F64.P2.Inst
public import Mathri.Special.Logistic.Promise
public import Mathri.Promise.Alt64
public import Mathri.Sinh.F64.AnyMode.Full

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64

/-- The entry for `Mathri.Registry.altModes64`. -/
def lt2 : AltMode64 where
  F := logit64
  onRun g := fun | .cr => False | .p n => Spec64 DomUnit logit LogitEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLogit P2.Inst.logit_p2
  alt := ltFn true Mathri.Log.F64.CR.FastData.P Mathri.Log.F64.CR.NoFma.Data.N "mathri_logit_p2_any"
  bound := wEvery64
  anyMode := Mathri.Sinh.runAlt64_every (P := fun f => Spec64 DomUnit logit LogitEnds64 f 2)
    P2.Inst.logit_p2.sound fun m _ => ltFn_spec _ m
  theorem_ := "Mathri.Special.Logistic.F64.AnyMode.lt2"

end Mathri.Special.Logistic.F64.AnyMode
