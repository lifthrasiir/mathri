/-
`mathri_xlogy_p2`: the binary64 `xlogy` within 4 ulp, with no axiom (`Mathri.Special.Xlogy.F64.xlogy_spec`), around the
body of `mathri_log_p0` (`certified`) or of its FMA-free variant (`noFma`).
-/
module

public import Mathri.Special.Xlogy.F64.P2.Spec
public import Mathri.Log.F64.Inst

@[expose] public section

namespace Mathri.Special.Xlogy.F64.P2.Gen

open Mathri.Special.Xlogy Mathri.Special.Xlogy.F64 Mathri.F64.XLog

/-- With FMA. -/
def certified : CertifiedXlogy where
  fn := xlFn "xlogy" "" 0 0x3ff0000000000000 (lnIR "xlogy_log_p0" Log.F64.Inst.p0.fn.body) "mathri_xlogy_p2"
  p := 2
  theorem_ := "Mathri.Special.Xlogy.F64.P2.Gen.certified"
  sound := xlogy_spec _ _ Log.F64.Inst.p0.sound _

/-- Without FMA. -/
def noFma : CertifiedXlogy where
  fn := xlFn "xlogy" "_nofma" 0 0x3ff0000000000000 (lnIR "xlogy_log_p0_nofma" Log.F64.Inst.p0NoFma.fn.body) "mathri_xlogy_p2"
  p := 2
  theorem_ := "Mathri.Special.Xlogy.F64.P2.Gen.noFma"
  sound := xlogy_spec _ _ Log.F64.Inst.p0NoFma.sound _

end Mathri.Special.Xlogy.F64.P2.Gen
