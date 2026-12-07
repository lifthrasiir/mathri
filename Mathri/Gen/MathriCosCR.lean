/-
`mathri_cos_cr`: the correctly rounded binary64 `cos` on every input, with the fast path (the
`sin` one at the table entry `k + 64`) and the accurate path when its test fails.
Axiom: `Mathri.TMD.cos_tmd`.
-/
import Mathri.Cos.C64CR

namespace Mathri.Gen.MathriCosCR

open Mathri.Cos

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedCos64CR where
  fn := c64CosCRFn "mathri_cos_cr"
  theorem_ := "Mathri.Gen.MathriCosCR.certified"
  sound := c64CosCRFn_spec "mathri_cos_cr"

end Mathri.Gen.MathriCosCR
