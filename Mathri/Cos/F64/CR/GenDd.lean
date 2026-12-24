/-
`mathri_cos_cr_dd`: the correctly rounded binary64 `cos` on every input, with the fast path (the
`sin` one at the table entry `k + 64`) and the accurate path when its test fails.
Axiom: `Mathri.TMD.cos_tmd`.
It is the second stage of `mathri_cos_cr`.
-/
module

public import Mathri.Cos.F64.CR.Fn

@[expose] public section

namespace Mathri.Cos.F64.CR.GenDd

open Mathri.Cos

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedCos64CR where
  fn := c64CosCRFn "mathri_cos_cr_dd"
  theorem_ := "Mathri.Cos.F64.CR.GenDd.certified"
  sound := c64CosCRFn_spec "mathri_cos_cr_dd"

end Mathri.Cos.F64.CR.GenDd
