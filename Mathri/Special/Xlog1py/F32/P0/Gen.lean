/-
`mathri_xlog1pyf_p0`: `xlog1pyf` within one ulp, with no axiom (`Mathri.F32.XLog.xlFn_spec`): `x·log(1 + y)` in
binary64, around the body of `mathri_log1p_p0` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Special.Xlog1py.F32.P0.Spec
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Xlog1py.F32.P0.Gen

open Mathri.Special.Xlog1py Mathri.Special.Xlog1py.F32 Mathri.F32.XLog

/-- With FMA. -/
def certified : CertifiedXlog1pyf where
  fn := xlFn "xlog1pyf" "" 0xbf800000 0 Log1p.F64.P0.Inst.log1p_p0.fn "mathri_xlog1pyf_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlog1py.F32.P0.Gen.certified"
  sound := xlog1py_spec _ Log1p.F64.P0.Inst.log1p_p0.sound _

/-- Without FMA. -/
def noFma : CertifiedXlog1pyf where
  fn := xlFn "xlog1pyf" "_nofma" 0xbf800000 0 Log1p.F64.P0.Inst.log1p_p0NoFma.fn "mathri_xlog1pyf_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlog1py.F32.P0.Gen.noFma"
  sound := xlog1py_spec _ Log1p.F64.P0.Inst.log1p_p0NoFma.sound _

end Mathri.Special.Xlog1py.F32.P0.Gen
