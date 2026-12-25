/-
`mathri_acsc_p3`: the binary64 `acsc` of `Mathri.Acsc.F64.Fn` on the FMA-free `atan2_p0`, within `8` ulp
with no axiom (`Mathri.Acsc.acscF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Acsc.F64.Fn
public import Mathri.Acsc.Spec
import Mathri.Acsc.F64.Spec
public import Mathri.Atan2.F64.P0.Inst

@[expose] public section

namespace Mathri.Acsc.F64.P3.Gen

/-- `mathri_acsc_p3`. -/
def certified : CertifiedAcsc where
  fn := acscFn Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.fn "mathri_acsc_p3"
  p := 3
  theorem_ := "Mathri.Acsc.F64.P3.Gen.certified"
  sound := by
    rw [funext (acscFn_run _ _)]
    exact acscF_spec Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.sound

end Mathri.Acsc.F64.P3.Gen
