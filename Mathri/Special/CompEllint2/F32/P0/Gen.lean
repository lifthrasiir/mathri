/-
`mathri_comp_ellint_2f_p0`: the binary64 `mathri_comp_ellint_2_p16` on the binary32 argument, rounded
once: faithful with no axiom (`Mathri.Special.CompEllint2.efF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Special.CompEllint2.F64.P16.Gen
import Mathri.Special.CompEllint2.F32.Spec

@[expose] public section

namespace Mathri.Special.CompEllint2.F32.P0.Gen

/-- `mathri_comp_ellint_2f_p0`. -/
def certified : CertifiedEf where
  fn := Mathri.IR.via64 "ellint_2_nf" F64.P16.Gen.certified.fn "mathri_comp_ellint_2f_p0"
  p := 0
  theorem_ := "Mathri.Special.CompEllint2.F32.P0.Gen.certified"
  sound := by
    rw [funext (Mathri.IR.via64_run _ _ _),
      show F64.P16.Gen.certified.fn.run = eF from funext (eFn_run _)]
    exact efF_spec

end Mathri.Special.CompEllint2.F32.P0.Gen
