/-
`mathri_log2f_p5`: the binary32 `log2f` within `2^5` ulp, one pass on 256 intervals with a quadratic
(`Mathri.Log.LT.ltFn`), with `mathri_log2f_p0` as the slow path; `p5NoFma`, the same without FMA. No
axiom.
-/
module

public import Mathri.Log2.F32.P5.Data
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.P0.Gen

@[expose] public section

namespace Mathri.Log2.F32.P5.Gen

open Mathri.Log.LT Mathri.Log2

/-- Within `2^5` ulp. -/
def p5 : CertifiedLog2f where
  fn := ltFn false Data.P F32.Inst.p0.fn "mathri_log2f_p5"
  p := 5
  theorem_ := "Mathri.Log2.F32.P5.Gen.p5"
  sound := ltFn_spec Data.inst Data.one F32.Inst.p0.sound _

/-- Within `2^5` ulp, without FMA. -/
def p5NoFma : CertifiedLog2f where
  fn := ltFn true Data.PN F32.P0.Gen.noFma.fn "mathri_log2f_p5"
  p := 5
  theorem_ := "Mathri.Log2.F32.P5.Gen.p5NoFma"
  sound := ltFn_spec Data.instN Data.oneN F32.P0.Gen.noFma.sound _

end Mathri.Log2.F32.P5.Gen
