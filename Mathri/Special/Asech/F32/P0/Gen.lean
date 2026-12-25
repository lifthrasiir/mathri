/-
`mathri_asechf_p0`: the binary64 `mathri_asech_p3` on the binary32 argument, rounded once: faithful with no
axiom (`Mathri.Special.Asech.asechf_ok`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Asech.F64.P3.Gen
import Mathri.Special.Asech.F32.Spec

@[expose] public section

namespace Mathri.Special.Asech.F32.P0.Gen

/-- `mathri_asechf_p0`. -/
def certified : CertifiedAsechf where
  fn := Mathri.IR.via64 "asech_nf" F64.P3.Gen.certified.fn "mathri_asechf_p0"
  p := 0
  theorem_ := "Mathri.Special.Asech.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _)]
    exact asechf_ok (by decide) F64.P3.Gen.certified.sound

end Mathri.Special.Asech.F32.P0.Gen
