/-
`mathri_tan_cr`: the correctly rounded binary64 `tan` on every input, with the fast path (the faithful
`tan`'s quotient within `2^-61` and Ziv's test) and the integer accurate path when the test fails.
Axiom: `Mathri.TMD.tan_tmd`.
-/
import Mathri.Tan.C64CR

namespace Mathri.Gen.MathriTanCR

open Mathri.Tan

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64CR where
  fn := tanCRFn "mathri_tan_cr"
  theorem_ := "Mathri.Gen.MathriTanCR.certified"
  sound := tanCRFn_spec "mathri_tan_cr"

end Mathri.Gen.MathriTanCR
