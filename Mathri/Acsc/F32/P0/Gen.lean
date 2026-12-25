/-
`mathri_acscf_p0`: the binary64 `mathri_acsc_p3` on the binary32 argument, rounded once: faithful with no
axiom (`Mathri.Acsc.acscf_ok`). No FMA: it serves both ladders.
-/
module

public import Mathri.Acsc.F64.P3.Gen
import Mathri.Acsc.F32.Spec

@[expose] public section

namespace Mathri.Acsc.F32.P0.Gen

/-- `mathri_acscf_p0`. -/
def certified : CertifiedAcscf where
  fn := Mathri.IR.via64 "acsc_nf" F64.P3.Gen.certified.fn "mathri_acscf_p0"
  p := 0
  theorem_ := "Mathri.Acsc.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _)]
    exact acscf_ok (by decide) F64.P3.Gen.certified.sound

end Mathri.Acsc.F32.P0.Gen
