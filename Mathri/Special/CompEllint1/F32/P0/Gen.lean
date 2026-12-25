/-
`mathri_comp_ellint_1f_p0`: the binary64 `mathri_comp_ellint_1_p5` on the binary32 argument, rounded
once: faithful with no axiom (`Mathri.Special.CompEllint1.kfF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Special.CompEllint1.F64.P5.Gen
import Mathri.Special.CompEllint1.F32.Spec

@[expose] public section

namespace Mathri.Special.CompEllint1.F32.P0.Gen

/-- `mathri_comp_ellint_1f_p0`. -/
def certified : CertifiedKf where
  fn := Mathri.IR.via64 "ellint_1_nf" F64.P5.Gen.certified.fn "mathri_comp_ellint_1f_p0"
  p := 0
  theorem_ := "Mathri.Special.CompEllint1.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _),
      show F64.P5.Gen.certified.fn.run = kF from funext (kFn_run _)]
    exact kfF_spec

end Mathri.Special.CompEllint1.F32.P0.Gen
