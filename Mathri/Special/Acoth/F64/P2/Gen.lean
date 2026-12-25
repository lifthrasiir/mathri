/-
`mathri_acoth_p2`: the binary64 `acoth` of `Mathri.Special.Acoth.F64.Fn` on the FMA-free `log1p_p0`, within `4` ulp
with no axiom (`Mathri.Special.Acoth.acothF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Acoth.F64.Fn
public import Mathri.Special.Acoth.Spec
import Mathri.Special.Acoth.F64.Spec
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Acoth.F64.P2.Gen

/-- `mathri_acoth_p2`. -/
def certified : CertifiedAcoth where
  fn := acothFn Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.fn "mathri_acoth_p2"
  p := 2
  theorem_ := "Mathri.Special.Acoth.F64.P2.Gen.certified"
  sound := by
    rw [funext (acothFn_run _ _)]
    exact acothF_spec Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma.sound

end Mathri.Special.Acoth.F64.P2.Gen
