/-
`mathri_asec_p3`: the binary64 `asec` of `Mathri.Special.Asec.F64.Fn` on the FMA-free `atan2_p0`, within `8` ulp
with no axiom (`Mathri.Special.Asec.asecF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Asec.F64.Fn
public import Mathri.Special.Asec.Spec
import Mathri.Special.Asec.F64.Spec
public import Mathri.Atan2.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Asec.F64.P3.Gen

/-- `mathri_asec_p3`. -/
def certified : CertifiedAsec where
  fn := asecFn Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.fn "mathri_asec_p3"
  p := 3
  theorem_ := "Mathri.Special.Asec.F64.P3.Gen.certified"
  sound := by
    rw [funext (asecFn_run _ _)]
    exact asecF_spec Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.sound

end Mathri.Special.Asec.F64.P3.Gen
