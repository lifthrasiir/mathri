/-
`mathri_asech_p0`: the binary64 `asech` of `Mathri.Special.Asech.F64.P0.Fn` on the kernel data of the binary64
`log2`: faithful with no axiom (`Mathri.Special.Asech.P0.asechF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Asech.F64.P0.Fn
public import Mathri.Special.Asech.Spec
import Mathri.Special.Asech.F64.P0.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Special.Asech.F64.P0.Gen

open Mathri.Log2.F64.Data

/-- `mathri_asech_p0`. -/
def certified : CertifiedAsech where
  fn := Mathri.Special.Asech.P0.asechFn W "mathri_asech_p0"
  p := 0
  theorem_ := "Mathri.Special.Asech.F64.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.Special.Asech.P0.asechFn_run W _)]
    exact Mathri.Special.Asech.P0.asechF_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

end Mathri.Special.Asech.F64.P0.Gen
