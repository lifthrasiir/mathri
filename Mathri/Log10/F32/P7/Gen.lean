/-
`mathri_log10f_p7`, the binary32 `log10` within 2^7 ulp with no axiom (`Mathri.Log10.lgsFn_spec`):
`mathri_log2f_p6` (`Mathri.Log2.F32.P6.Gen`) times `RN(log10 2)`, in binary32. `p7NoFma`: the same
on the FMA-free `mathri_log2f_p6`.
-/
module

public import Mathri.Log10.F32.PnFn
public import Mathri.Log2.F32.P6.Gen

@[expose] public section

namespace Mathri.Log10.F32.P7.Gen

open Mathri.Log10

/-- Within `2^7` ulp. -/
def p7 : CertifiedLog10f where
  fn := lgsFn Log2.F32.P6.Gen.p6.fn "mathri_log10f_p7"
  p := 7
  theorem_ := "Mathri.Log10.F32.P7.Gen.p7"
  sound := lgsFn_spec (N := 6) (by norm_num) (by norm_num) Log2.F32.P6.Gen.p6.sound _

/-- Within `2^7` ulp, without FMA. -/
def p7NoFma : CertifiedLog10f where
  fn := lgsFn Log2.F32.P6.Gen.p6NoFma.fn "mathri_log10f_p7"
  p := 7
  theorem_ := "Mathri.Log10.F32.P7.Gen.p7NoFma"
  sound := lgsFn_spec (N := 6) (by norm_num) (by norm_num) Log2.F32.P6.Gen.p6NoFma.sound _

end Mathri.Log10.F32.P7.Gen
