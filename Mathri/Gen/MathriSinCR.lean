/-
`mathri_sin_cr`: the correctly rounded binary64 `sin` on every input, with the fast path (the
faithful family's reductions and table, a double-double kernel and Ziv's test) and the accurate path
when the test fails. Axiom: `Mathri.TMD.sin_tmd`.
-/
import Mathri.Sin.C64FnCR

namespace Mathri.Gen.MathriSinCR

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64CR where
  fn := c64CRFn "mathri_sin_cr"
  theorem_ := "Mathri.Gen.MathriSinCR.certified"
  sound := c64CRFn_spec "mathri_sin_cr"

end Mathri.Gen.MathriSinCR
