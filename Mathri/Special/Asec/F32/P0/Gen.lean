/-
`mathri_asecf_p0`: the binary64 `mathri_asec_p3` on the binary32 argument, rounded once: faithful with no
axiom (`Mathri.Special.Asec.asecf_ok`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Asec.F64.P3.Gen
import Mathri.Special.Asec.F32.Spec

@[expose] public section

namespace Mathri.Special.Asec.F32.P0.Gen

/-- `mathri_asecf_p0`. -/
def certified : CertifiedAsecf where
  fn := Mathri.IR.via64 "asec_nf" F64.P3.Gen.certified.fn "mathri_asecf_p0"
  p := 0
  theorem_ := "Mathri.Special.Asec.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _)]
    exact asecf_ok (by decide) F64.P3.Gen.certified.sound

end Mathri.Special.Asec.F32.P0.Gen
