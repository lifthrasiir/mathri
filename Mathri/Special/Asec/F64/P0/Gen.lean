/-
`mathri_asec_p0`: the binary64 `asec` of `Mathri.Special.Asec.F64.P0.Fn` on the core of the binary64 `atan_p0`
(`Mathri.Atan.F64.P0.Data`): faithful with no axiom (`Mathri.Special.Asec.P0.asecF_spec`). No FMA: it serves both
ladders.
-/
module

public import Mathri.Special.Asec.F64.P0.Fn
public import Mathri.Special.Asec.Spec
import Mathri.Special.Asec.F64.P0.Spec
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Asec.F64.P0.Gen

open Mathri.Atan.F64.P0.Data

/-- `mathri_asec_p0`. -/
def certified : CertifiedAsec where
  fn := Mathri.Special.Asec.P0.asecFn W "mathri_asec_p0"
  p := 0
  theorem_ := "Mathri.Special.Asec.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Special.Asec.P0.asecFn_run W _)]
    exact Mathri.Special.Asec.P0.asecF_spec Mathri.Atan.F64.P0.Inst.ker

end Mathri.Special.Asec.F64.P0.Gen
