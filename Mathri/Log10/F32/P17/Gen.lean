/-
`mathri_log10f_p17`, the binary32 `log10` within 2^17 ulp with no axiom (`Mathri.Log10.lgsFn_spec`):
`mathri_log2f_p16` (`Mathri.Log2.F32.P16.Gen`) times `RN(log10 2)`, in binary32. `p17NoFma`: the same
on the FMA-free `mathri_log2f_p16`.
-/
module

public import Mathri.Log10.F32.PnFn
public import Mathri.Log2.F32.P16.Gen

@[expose] public section

namespace Mathri.Log10.F32.P17.Gen

open Mathri.Log10

/-- Within `2^17` ulp. -/
def p17 : CertifiedLog10f where
  fn := lgsFn Log2.F32.P16.Gen.p16.fn "mathri_log10f_p17"
  p := 17
  theorem_ := "Mathri.Log10.F32.P17.Gen.p17"
  sound := lgsFn_spec (N := 16) (by norm_num) (by norm_num) Log2.F32.P16.Gen.p16.sound _

/-- Within `2^17` ulp, without FMA. -/
def p17NoFma : CertifiedLog10f where
  fn := lgsFn Log2.F32.P16.Gen.p16NoFma.fn "mathri_log10f_p17"
  p := 17
  theorem_ := "Mathri.Log10.F32.P17.Gen.p17NoFma"
  sound := lgsFn_spec (N := 16) (by norm_num) (by norm_num) Log2.F32.P16.Gen.p16NoFma.sound _

end Mathri.Log10.F32.P17.Gen
