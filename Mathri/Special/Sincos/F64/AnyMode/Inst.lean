/-
`mathri_sincos_p0` with FMA in the directed modes, with no change of mode: `Mathri.Sin.ahSinCosFn`
(`Mathri.AltIn`).
-/
module

public import Mathri.Special.Sincos.Promise
public import Mathri.Promise.AltIn
public import Mathri.Sin.F64.AnyMode.SinCos
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Special.Sincos.F64.AnyMode.Inst

open Mathri.IR Mathri.Sin Mathri.Sin.F64.TableData

/-- `mathri_sincos_p0` in the directed modes. -/
def p0 : AltIn where
  F := sincos
  onRun f := Spec64 f 0
  promise_iff f := by
    show Spec64 f.run 0 ↔ Spec64 (f.runM .nearest) 0
    rw [f.runM_nearest]
  fn := ahSinCosFn T.ws true "mathri_sincos_p0"
  directed m hm := by
    show Spec64 ((ahSinCosFn T.ws true "mathri_sincos_p0").runM m) 0
    rw [funext (ahSinCosFn_runM T.ws true "mathri_sincos_p0" m)]
    exact ahSinCos_spec T_ok d1TabCR_ok ahTurn_ok (.inl ⟨hm, rfl⟩)
  theorem_ := "Mathri.Special.Sincos.F64.AnyMode.Inst.p0"

end Mathri.Special.Sincos.F64.AnyMode.Inst
