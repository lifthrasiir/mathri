/-
`mathri_sin_cr`: the correctly rounded binary64 `sin` on every input, with the fast path (the
faithful family's reductions and table, a double-double kernel and Ziv's test) and the accurate path
when the test fails. Axiom: `Mathri.TMD.sin_tmd`.
-/
module

public import Mathri.Sin.F64.CR.Fn

@[expose] public section

namespace Mathri.Sin.F64.CR.Gen

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64CR where
  fn := c64CRFn "mathri_sin_cr"
  theorem_ := "Mathri.Sin.F64.CR.Gen.certified"
  sound := c64CRFn_spec "mathri_sin_cr"

end Mathri.Sin.F64.CR.Gen
