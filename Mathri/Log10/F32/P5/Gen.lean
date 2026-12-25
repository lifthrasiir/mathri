/-
`mathri_log10f_p5`: the binary32 `log10f` within `2^5` ulp, one pass on 256 intervals with a quadratic
(`Mathri.Log.LT.ltFn`), with `mathri_log10f_p0` as the slow path; `p5NoFma`, the same without FMA. No
axiom.
-/
module

public import Mathri.Log10.F32.P5.Data
public import Mathri.Log10.F32.P0.Gen

@[expose] public section

namespace Mathri.Log10.F32.P5.Gen

open Mathri.Log.LT Mathri.Log10

/-- Within `2^5` ulp. -/
def p5 : CertifiedLog10f where
  fn := ltFn false Data.P F32.P0.Gen.certified.fn "mathri_log10f_p5"
  p := 5
  theorem_ := "Mathri.Log10.F32.P5.Gen.p5"
  sound := ltFn_spec Data.inst Data.one F32.P0.Gen.certified.sound _

/-- Within `2^5` ulp, without FMA. -/
def p5NoFma : CertifiedLog10f where
  fn := ltFn true Data.PN F32.P0.Gen.noFma.fn "mathri_log10f_p5"
  p := 5
  theorem_ := "Mathri.Log10.F32.P5.Gen.p5NoFma"
  sound := ltFn_spec Data.instN Data.oneN F32.P0.Gen.noFma.sound _

end Mathri.Log10.F32.P5.Gen
