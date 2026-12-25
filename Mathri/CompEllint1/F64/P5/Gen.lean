/-
`mathri_comp_ellint_1_p5`: `(π/2)/agm(1, √((1 - k)(1 + k)))`: within `32` ulp with no axiom
(`Mathri.CompEllint1.kF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.CompEllint1.F64.Fn
public import Mathri.CompEllint1.Spec
import Mathri.CompEllint1.F64.Spec

@[expose] public section

namespace Mathri.CompEllint1.F64.P5.Gen

/-- `mathri_comp_ellint_1_p5`. -/
def certified : CertifiedK where
  fn := kFn "mathri_comp_ellint_1_p5"
  p := 5
  theorem_ := "Mathri.CompEllint1.F64.P5.Gen.certified"
  sound := by
    rw [funext (kFn_run _)]
    exact kF_spec

end Mathri.CompEllint1.F64.P5.Gen
