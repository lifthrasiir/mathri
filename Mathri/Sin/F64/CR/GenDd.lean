/-
`mathri_sin_cr_dd`: the correctly rounded binary64 `sin` on every input, with the fast path (the
faithful family's reductions and table, a double-double kernel and Ziv's test) and the accurate path
when the test fails. Axiom: `Mathri.TMD.sin_tmd`.
It is the second stage of `mathri_sin_cr`.
-/
module

public import Mathri.Sin.F64.CR.Fn

@[expose] public section

namespace Mathri.Sin.F64.CR.GenDd

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64CR where
  fn := c64CRFn "mathri_sin_cr_dd"
  theorem_ := "Mathri.Sin.F64.CR.GenDd.certified"
  sound := c64CRFn_spec "mathri_sin_cr_dd"

end Mathri.Sin.F64.CR.GenDd
