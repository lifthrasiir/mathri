/-
`mathri_cos_in`: a strict enclosure of the binary64 `cos` on every input, the base of
`mathri_cos_cr` in the directed rounding modes. The `sin_in` kernel at the table entry `k + 64`,
and the accurate path of `mathri_cos_cr` truncating; without FMA (`inNoFma`), the accurate path
alone. Axiom: `Mathri.TMD.cos_in_tmd`.
-/
module

public import Mathri.Cos.F64.IN.Fn
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Cos.F64.IN.Gen

open Mathri.Cos

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedCos64In where
  fn := c64CosInFn "mathri_cos_in"
  theorem_ := "Mathri.Cos.F64.IN.Gen.certified"
  sound := c64CosInFn_spec "mathri_cos_in"

set_option compiler.extract_closed false in
/-- The FMA-free variant: the accurate path alone, which has no FMA. -/
def inNoFma : CertifiedCos64In where
  fn := c64CosInNfFn "mathri_cos_in"
  theorem_ := "Mathri.Cos.F64.IN.Gen.inNoFma"
  sound := c64CosInNfFn_spec "mathri_cos_in"

end Mathri.Cos.F64.IN.Gen
