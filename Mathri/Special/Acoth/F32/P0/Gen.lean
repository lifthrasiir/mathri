/-
`mathri_acothf_p0`: the binary64 `mathri_acoth_p2` on the binary32 argument, rounded once: faithful with no
axiom (`Mathri.Special.Acoth.acothf_ok`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Acoth.F64.P2.Gen
import Mathri.Special.Acoth.F32.Spec

@[expose] public section

namespace Mathri.Special.Acoth.F32.P0.Gen

/-- `mathri_acothf_p0`. -/
def certified : CertifiedAcothf where
  fn := Mathri.IR.via64 "acoth_nf" F64.P2.Gen.certified.fn "mathri_acothf_p0"
  p := 0
  theorem_ := "Mathri.Special.Acoth.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _)]
    exact acothf_ok (by decide) F64.P2.Gen.certified.sound

end Mathri.Special.Acoth.F32.P0.Gen
