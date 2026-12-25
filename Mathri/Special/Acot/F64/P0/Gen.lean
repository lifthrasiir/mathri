/-
`mathri_acot_p0`: the binary64 `acot` of `Mathri.Special.Acot.F64.Fn` on the FMA-free `atan2_p0`: faithful with
no axiom (`Mathri.Special.Acot.acotF_spec`). No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Acot.F64.Fn
public import Mathri.Atan2.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Acot.F64.P0.Gen

/-- `mathri_acot_p0`. -/
def certified : CertifiedAcot where
  fn := acotFn Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.fn "mathri_acot_p0"
  p := 0
  theorem_ := "Mathri.Special.Acot.F64.P0.Gen.certified"
  sound := by
    rw [funext (acotFn_run _ _)]
    exact acotF_spec Mathri.Atan2.F64.P0.Inst.atan2_p0NoFma.sound

end Mathri.Special.Acot.F64.P0.Gen
