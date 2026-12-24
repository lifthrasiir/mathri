/-
`mathri_tan_cr_dd`: the correctly rounded binary64 `tan` on every input, with the fast path (the faithful
`tan`'s quotient within `2^-61` and Ziv's test) and the integer accurate path when the test fails.
Axiom: `Mathri.TMD.tan_tmd`.
It is the second stage of `mathri_tan_cr`.
-/
module

public import Mathri.Tan.F64.CR.Fn

@[expose] public section

namespace Mathri.Tan.F64.CR.GenDd

open Mathri.Tan

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64CR where
  fn := tanCRFn "mathri_tan_cr_dd"
  theorem_ := "Mathri.Tan.F64.CR.GenDd.certified"
  sound := tanCRFn_spec "mathri_tan_cr_dd"

end Mathri.Tan.F64.CR.GenDd
