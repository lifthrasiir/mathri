/-
`mathri_log10_p27`, the binary64 `log10` within 2^27 ulp with no axiom (`Mathri.Log10.lgsFnD_spec`):
`mathri_log2_p26` (`Mathri.Log2.F64.P26.Gen`) times `RN(log10 2)`. `p27NoFma`: the same on the
FMA-free `mathri_log2_p26`.
-/
module

public import Mathri.Log10.F64.PnFn
public import Mathri.Log2.F64.P26.Gen

@[expose] public section

namespace Mathri.Log10.F64.P27.Gen

open Mathri.Log10

/-- Within `2^27` ulp. -/
def p27 : CertifiedLog10 where
  fn := lgsFnD Log2.F64.P26.Gen.p26.fn "mathri_log10_p27"
  p := 27
  theorem_ := "Mathri.Log10.F64.P27.Gen.p27"
  sound := lgsFnD_spec (N := 26) (by norm_num) (by norm_num) Log2.F64.P26.Gen.p26.sound _

/-- Within `2^27` ulp, without FMA. -/
def p27NoFma : CertifiedLog10 where
  fn := lgsFnD Log2.F64.P26.Gen.p26NoFma.fn "mathri_log10_p27"
  p := 27
  theorem_ := "Mathri.Log10.F64.P27.Gen.p27NoFma"
  sound := lgsFnD_spec (N := 26) (by norm_num) (by norm_num) Log2.F64.P26.Gen.p26NoFma.sound _

end Mathri.Log10.F64.P27.Gen
