/-
`mathri_cos_in`: a strict enclosure of the binary64 `cos` on every input, the base of
`mathri_cos_cr` in the directed rounding modes. The `sin_in` kernel at the table entry `k + 64`,
and the accurate path of `mathri_cos_cr` truncating; without FMA (`inNoFma`), the `sin_in` kernel
without FMA at `k + 64`. Axiom: `Mathri.TMD.cos_in_tmd`.
-/
module

public import Mathri.Cos.F64.IN.Fn
public import Mathri.Cos.F64.IN.NoFma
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
/-- The FMA-free variant: the `sin_in` kernel without FMA at `k + 64`. -/
def inNoFma : CertifiedCos64In where
  fn := c64CosInNfFastFn "mathri_cos_in"
  theorem_ := "Mathri.Cos.F64.IN.Gen.inNoFma"
  sound := c64CosInNfFastFn_spec "mathri_cos_in"

end Mathri.Cos.F64.IN.Gen
