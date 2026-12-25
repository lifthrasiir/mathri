/-
`mathri_log_ndtrf_p0` (docs/log_ndtrf.md): the binary32 `log_ndtr` within an ulp in
round-to-nearest, with no axiom, on the bodies of `mathri_erfc_p0`, `mathri_log1p_p0` and
`mathri_log_p1` without FMA. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Spec
public import Mathri.Special.LogNdtr.Promise
public import Mathri.Erfc.F64.P0.Gen
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log.F64.P1.Gen

@[expose] public section

namespace Mathri.Special.LogNdtr.F32.P0.Gen

/-- `mathri_log_ndtrf_p0`. -/
def p0 : CertifiedLogNdtrf where
  fn := lnFn Erfc.F64.P0.Gen.p0.fn Log1p.F64.P0.Inst.log1p_p0NoFma.fn Log.F64.P1.Gen.p1NoFma.fn
    "mathri_log_ndtrf_p0"
  p := 0
  theorem_ := "Mathri.Special.LogNdtr.F32.P0.Gen.p0"
  sound := lnFn_spec Erfc.F64.P0.Gen.p0.sound Log1p.F64.P0.Inst.log1p_p0NoFma.sound
    Log.F64.P1.Gen.p1NoFma.sound _

end Mathri.Special.LogNdtr.F32.P0.Gen
