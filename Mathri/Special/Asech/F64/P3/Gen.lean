/-
`mathri_asech_p3`: the binary64 `asech` of `Mathri.Special.Asech.F64.Fn` on the FMA-free `asinh_p0`, within `8` ulp
with no axiom (`Mathri.Special.Asech.asechF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Asech.F64.Fn
public import Mathri.Special.Asech.Spec
import Mathri.Special.Asech.F64.Spec
public import Mathri.Asinh.F64.P0.NoFma

@[expose] public section

namespace Mathri.Special.Asech.F64.P3.Gen

/-- `mathri_asech_p3`. -/
def certified : CertifiedAsech where
  fn := asechFn Mathri.Asinh.F64.P0.NoFma.asinh_p0NoFma.fn "mathri_asech_p3"
  p := 3
  theorem_ := "Mathri.Special.Asech.F64.P3.Gen.certified"
  sound := by
    rw [funext (asechFn_run _ _)]
    exact asechF_spec Mathri.Asinh.F64.P0.NoFma.asinh_p0NoFma.sound

end Mathri.Special.Asech.F64.P3.Gen
