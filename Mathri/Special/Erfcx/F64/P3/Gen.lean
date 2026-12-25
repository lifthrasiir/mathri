/-
`mathri_erfcx_p3` (docs/erfcx.md): the binary64 `erfcx` within 8 ulp in round-to-nearest, with no
axiom, on the bodies of `mathri_exp_p0` and `mathri_erfc_p0` without FMA. The program has no FMA: it
serves both ladders.
-/
module

public import Mathri.Special.Erfcx.F64.P3.Spec
public import Mathri.Special.Erfcx.Promise
public import Mathri.Erfc.F64.P0.Gen
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.Gen

/-- `mathri_erfcx_p3`. -/
def p3 : CertifiedErfcx where
  fn := ecFn Exp.F64.Inst.p0NoFma.fn Erfc.F64.P0.Gen.p0.fn "mathri_erfcx_p3"
  p := 3
  theorem_ := "Mathri.Special.Erfcx.F64.P3.Gen.p3"
  sound := ecFn_spec Exp.F64.Inst.p0NoFma.sound Erfc.F64.P0.Gen.p0.sound _

end Mathri.Special.Erfcx.F64.P3.Gen
