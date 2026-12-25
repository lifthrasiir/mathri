/-
`mathri_acsch_p0`: the binary64 `acsch` of `Mathri.Acsch.F64.P0.Fn` on the kernel data of the binary64
`log2`: faithful with no axiom (`Mathri.Acsch.P0.acschF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Acsch.F64.P0.Fn
public import Mathri.Acsch.Spec
import Mathri.Acsch.F64.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Acsch.F64.P0.Gen

open Mathri.Log2.F64.Data

/-- `mathri_acsch_p0`. -/
def certified : CertifiedAcsch where
  fn := Mathri.Acsch.P0.acschFn W "mathri_acsch_p0"
  p := 0
  theorem_ := "Mathri.Acsch.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Acsch.P0.acschFn_run W _)]
    exact Mathri.Acsch.P0.acschF_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

end Mathri.Acsch.F64.P0.Gen
