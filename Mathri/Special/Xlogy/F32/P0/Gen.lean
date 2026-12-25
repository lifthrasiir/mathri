/-
`mathri_xlogyf_p0`: `xlogyf` within one ulp, with no axiom (`Mathri.F32.XLog.xlFn_spec`): `x·log(y)` in
binary64, around the body of `mathri_log_p0` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Special.Xlogy.F32.P0.Spec
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Xlogy.F32.P0.Gen

open Mathri.Special.Xlogy Mathri.Special.Xlogy.F32 Mathri.F32.XLog

/-- With FMA. -/
def certified : CertifiedXlogyf where
  fn := xlFn "xlogyf" "" 0 0x3f800000 Log.F64.Inst.p0.fn "mathri_xlogyf_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlogy.F32.P0.Gen.certified"
  sound := xlogy_spec _ Log.F64.Inst.p0.sound _

/-- Without FMA. -/
def noFma : CertifiedXlogyf where
  fn := xlFn "xlogyf" "_nofma" 0 0x3f800000 Log.F64.Inst.p0NoFma.fn "mathri_xlogyf_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlogy.F32.P0.Gen.noFma"
  sound := xlogy_spec _ Log.F64.Inst.p0NoFma.sound _

end Mathri.Special.Xlogy.F32.P0.Gen
