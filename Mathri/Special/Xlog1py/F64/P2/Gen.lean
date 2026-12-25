/-
`mathri_xlog1py_p2`: the binary64 `xlog1py` within 4 ulp, with no axiom (`Mathri.Special.Xlog1py.F64.xlog1py_spec`), around the
body of `mathri_log1p_p0` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Special.Xlog1py.F64.P2.Spec
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.Xlog1py.F64.P2.Gen

open Mathri.Special.Xlog1py Mathri.Special.Xlog1py.F64 Mathri.F64.XLog

/-- With FMA. -/
def certified : CertifiedXlog1py where
  fn := xlFn "xlog1py" "" 0xbff0000000000000 0 (lnIR "xlog1py_log1p_p0" Log1p.F64.P0.Inst.log1p_p0.fn.body) "mathri_xlog1py_p2"
  p := 2
  theorem_ := "Mathri.Special.Xlog1py.F64.P2.Gen.certified"
  sound := xlog1py_spec _ _ Log1p.F64.P0.Inst.log1p_p0.sound _

/-- Without FMA. -/
def noFma : CertifiedXlog1py where
  fn := xlFn "xlog1py" "_nofma" 0xbff0000000000000 0 (lnIR "xlog1py_log1p_p0_nofma" Log1p.F64.P0.Inst.log1p_p0NoFma.fn.body) "mathri_xlog1py_p2"
  p := 2
  theorem_ := "Mathri.Special.Xlog1py.F64.P2.Gen.noFma"
  sound := xlog1py_spec _ _ Log1p.F64.P0.Inst.log1p_p0NoFma.sound _

end Mathri.Special.Xlog1py.F64.P2.Gen
