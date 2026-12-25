/-
`mathri_acsc_p0`: the binary64 `acsc` of `Mathri.Acsc.F64.P0.Fn` on the core of the binary64 `atan_p0`
(`Mathri.Atan.F64.P0.Data`): faithful with no axiom (`Mathri.Acsc.P0.acscF_spec`). No FMA: it serves both
ladders.
-/
module

public import Mathri.Acsc.F64.P0.Fn
public import Mathri.Acsc.Spec
import Mathri.Acsc.F64.P0.Spec
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Acsc.F64.P0.Gen

open Mathri.Atan.F64.P0.Data

/-- `mathri_acsc_p0`. -/
def certified : CertifiedAcsc where
  fn := Mathri.Acsc.P0.acscFn W "mathri_acsc_p0"
  p := 0
  theorem_ := "Mathri.Acsc.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Acsc.P0.acscFn_run W _)]
    exact Mathri.Acsc.P0.acscF_spec Mathri.Atan.F64.P0.Inst.ker

end Mathri.Acsc.F64.P0.Gen
