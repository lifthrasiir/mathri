/-
`mathri_comp_ellint_2_p16`: `K(k)` times one minus the weighted squares of the
differences of its iteration: within `2^16` ulp with no axiom
(`Mathri.Special.CompEllint2.eF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.CompEllint2.F64.Fn
public import Mathri.Special.CompEllint2.Spec
import Mathri.Special.CompEllint2.F64.Spec

@[expose] public section

namespace Mathri.Special.CompEllint2.F64.P16.Gen

/-- `mathri_comp_ellint_2_p16`. -/
def certified : CertifiedE where
  fn := eFn "mathri_comp_ellint_2_p16"
  p := 16
  theorem_ := "Mathri.Special.CompEllint2.F64.P16.Gen.certified"
  sound := by
    rw [funext (eFn_run _)]
    exact eF_spec

end Mathri.Special.CompEllint2.F64.P16.Gen
