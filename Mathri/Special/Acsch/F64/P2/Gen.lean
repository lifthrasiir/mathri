/-
`mathri_acsch_p2`: the binary64 `acsch` of `Mathri.Special.Acsch.F64.Fn` on the FMA-free `asinh_p0`, within `4` ulp
with no axiom (`Mathri.Special.Acsch.acschF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Acsch.F64.Fn
public import Mathri.Special.Acsch.Spec
import Mathri.Special.Acsch.F64.Spec
public import Mathri.Asinh.F64.P0.NoFma

@[expose] public section

namespace Mathri.Special.Acsch.F64.P2.Gen

/-- `mathri_acsch_p2`. -/
def certified : CertifiedAcsch where
  fn := acschFn Mathri.Asinh.F64.P0.NoFma.asinh_p0NoFma.fn "mathri_acsch_p2"
  p := 2
  theorem_ := "Mathri.Special.Acsch.F64.P2.Gen.certified"
  sound := by
    rw [funext (acschFn_run _ _)]
    exact acschF_spec Mathri.Asinh.F64.P0.NoFma.asinh_p0NoFma.sound

end Mathri.Special.Acsch.F64.P2.Gen
