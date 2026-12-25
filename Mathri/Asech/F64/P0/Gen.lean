/-
`mathri_asech_p0`: the binary64 `asech` of `Mathri.Asech.F64.P0.Fn` on the kernel data of the binary64
`log2`: faithful with no axiom (`Mathri.Asech.P0.asechF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Asech.F64.P0.Fn
public import Mathri.Asech.Spec
import Mathri.Asech.F64.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Asech.F64.P0.Gen

open Mathri.Log2.F64.Data

/-- `mathri_asech_p0`. -/
def certified : CertifiedAsech where
  fn := Mathri.Asech.P0.asechFn W "mathri_asech_p0"
  p := 0
  theorem_ := "Mathri.Asech.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Asech.P0.asechFn_run W _)]
    exact Mathri.Asech.P0.asechF_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

end Mathri.Asech.F64.P0.Gen
