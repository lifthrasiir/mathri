/-
`mathri_log_ndtr_p5` (docs/log_ndtr.md): the binary64 `log_ndtr` within 32 ulp in round-to-nearest,
with no axiom, on the bodies of `mathri_erfcx_p3`, `mathri_exp_p0`, `mathri_log1p_p0` and
`mathri_log_p1` without FMA. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Special.LogNdtr.F64.P5.Spec
public import Mathri.Special.LogNdtr.Promise
public import Mathri.Special.Erfcx.F64.P3.Gen
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log.F64.P1.Gen

@[expose] public section

namespace Mathri.Special.LogNdtr.F64.P5.Gen

/-- `mathri_log_ndtr_p5`. -/
def p5 : CertifiedLogNdtr where
  fn := ln64Fn Erfcx.F64.P3.Gen.p3.fn Exp.F64.Inst.p0NoFma.fn Log1p.F64.P0.Inst.log1p_p0NoFma.fn
    Log.F64.P1.Gen.p1NoFma.fn "mathri_log_ndtr_p5"
  p := 5
  theorem_ := "Mathri.Special.LogNdtr.F64.P5.Gen.p5"
  sound := ln64Fn_spec (Erfcx.ecFn_rel Exp.F64.Inst.p0NoFma.sound Erfc.F64.P0.Gen.p0.sound _)
    Exp.F64.Inst.p0NoFma.sound Log1p.F64.P0.Inst.log1p_p0NoFma.sound Log.F64.P1.Gen.p1NoFma.sound _

end Mathri.Special.LogNdtr.F64.P5.Gen
