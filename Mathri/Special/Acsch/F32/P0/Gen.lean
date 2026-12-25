/-
`mathri_acschf_p0`: the binary64 `mathri_acsch_p2` on the binary32 argument, rounded once: faithful with no
axiom (`Mathri.Special.Acsch.acschf_ok`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Acsch.F64.P2.Gen
import Mathri.Special.Acsch.F32.Spec

@[expose] public section

namespace Mathri.Special.Acsch.F32.P0.Gen

/-- `mathri_acschf_p0`. -/
def certified : CertifiedAcschf where
  fn := Mathri.IR.via64 "acsch_nf" F64.P2.Gen.certified.fn "mathri_acschf_p0"
  p := 0
  theorem_ := "Mathri.Special.Acsch.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _)]
    exact acschf_ok (by decide) F64.P2.Gen.certified.sound

end Mathri.Special.Acsch.F32.P0.Gen
