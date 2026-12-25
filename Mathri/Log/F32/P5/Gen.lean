/-
`mathri_logf_p5`: the binary32 `logf` within `2^5` ulp, one pass on 256 intervals with a quadratic
(`Mathri.Log.LT.ltFn`), with `mathri_logf_p0` as the slow path; `p5NoFma`, the same without FMA. No
axiom.
-/
module

public import Mathri.Log.F32.P5.Data
public import Mathri.Log.F32.Inst
public import Mathri.Log.F32.P0.Gen

@[expose] public section

namespace Mathri.Log.F32.P5.Gen

open Mathri.Log.LT Mathri.Log

/-- Within `2^5` ulp. -/
def p5 : CertifiedLogf where
  fn := ltFn false Data.P F32.Inst.p0.fn "mathri_logf_p5"
  p := 5
  theorem_ := "Mathri.Log.F32.P5.Gen.p5"
  sound := ltFn_log Data.inst Data.one F32.Inst.p0.sound _

/-- Within `2^5` ulp, without FMA. -/
def p5NoFma : CertifiedLogf where
  fn := ltFn true Data.PN F32.P0.Gen.noFma.fn "mathri_logf_p5"
  p := 5
  theorem_ := "Mathri.Log.F32.P5.Gen.p5NoFma"
  sound := ltFn_log Data.instN Data.oneN F32.P0.Gen.noFma.sound _

end Mathri.Log.F32.P5.Gen
