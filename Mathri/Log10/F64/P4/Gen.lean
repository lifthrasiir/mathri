/-
`mathri_log10_p4`, the binary64 `log10` within 2^4 ulp with no axiom (`Mathri.Log10.lgsFnD_spec`):
`mathri_log2_p3` (`Mathri.Log2.F64.P3.Gen`) times `RN(log10 2)`. `p4NoFma`: the same on the
FMA-free `mathri_log2_p3`.
-/
module

public import Mathri.Log10.F64.PnFn
public import Mathri.Log2.F64.P3.Gen

@[expose] public section

namespace Mathri.Log10.F64.P4.Gen

open Mathri.Log10

/-- Within `2^4` ulp. -/
def p4 : CertifiedLog10 where
  fn := lgsFnD Log2.F64.P3.Gen.p3.fn "mathri_log10_p4"
  p := 4
  theorem_ := "Mathri.Log10.F64.P4.Gen.p4"
  sound := lgsFnD_spec (N := 3) (by norm_num) (by norm_num) Log2.F64.P3.Gen.p3.sound _

/-- Within `2^4` ulp, without FMA. -/
def p4NoFma : CertifiedLog10 where
  fn := lgsFnD Log2.F64.P3.Gen.p3NoFma.fn "mathri_log10_p4"
  p := 4
  theorem_ := "Mathri.Log10.F64.P4.Gen.p4NoFma"
  sound := lgsFnD_spec (N := 3) (by norm_num) (by norm_num) Log2.F64.P3.Gen.p3NoFma.sound _

end Mathri.Log10.F64.P4.Gen
