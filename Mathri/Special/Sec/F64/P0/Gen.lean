/-
`mathri_sec_p0` (docs/sec.md): the binary64 `sec` within one ulp at every input, with no axiom
(`Mathri.Special.Cot.F64.P0.Spec`): the reductions and the pair kernel without FMA of `mathri_tan_p0`, divided
as double-doubles. It has no FMA and serves both ladders.
-/
module

public import Mathri.Special.Cot.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Sec.F64.P0.Gen

open Mathri.Special.Cot

/-- The certified function. -/
def certified : Mathri.Special.Sec.CertifiedSec where
  fn := fn64 .sec "sec_nf_kernel" "mathri_sec_p0"
  p := 0
  theorem_ := "Mathri.Special.Sec.F64.P0.Gen.certified"
  sound := fn64_sec _ _

end Mathri.Special.Sec.F64.P0.Gen
