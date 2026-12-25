/-
`mathri_acsc_p0`: the binary64 `acsc` of `Mathri.Special.Acsc.F64.P0.Fn` on the core of the binary64 `atan_p0`
(`Mathri.Atan.F64.P0.Data`): faithful with no axiom (`Mathri.Special.Acsc.P0.acscF_spec`). No FMA: it serves both
ladders.
-/
module

public import Mathri.Special.Acsc.F64.P0.Fn
public import Mathri.Special.Acsc.Spec
import Mathri.Special.Acsc.F64.P0.Spec
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Acsc.F64.P0.Gen

open Mathri.Atan.F64.P0.Data

/-- `mathri_acsc_p0`. -/
def certified : CertifiedAcsc where
  fn := Mathri.Special.Acsc.P0.acscFn W "mathri_acsc_p0"
  p := 0
  theorem_ := "Mathri.Special.Acsc.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Special.Acsc.P0.acscFn_run W _)]
    exact Mathri.Special.Acsc.P0.acscF_spec Mathri.Atan.F64.P0.Inst.ker

end Mathri.Special.Acsc.F64.P0.Gen
