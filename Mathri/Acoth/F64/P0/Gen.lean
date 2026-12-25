/-
`mathri_acoth_p0`: the binary64 `acoth` of `Mathri.Acoth.F64.P0.Fn` on the kernel data of the binary64
`log2`: faithful with no axiom (`Mathri.Acoth.P0.acothF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Acoth.F64.P0.Fn
public import Mathri.Acoth.Spec
import Mathri.Acoth.F64.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Acoth.F64.P0.Gen

open Mathri.Log2.F64.Data

/-- `mathri_acoth_p0`. -/
def certified : CertifiedAcoth where
  fn := Mathri.Acoth.P0.acothFn W "mathri_acoth_p0"
  p := 0
  theorem_ := "Mathri.Acoth.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Acoth.P0.acothFn_run W _)]
    exact Mathri.Acoth.P0.acothF_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

end Mathri.Acoth.F64.P0.Gen
