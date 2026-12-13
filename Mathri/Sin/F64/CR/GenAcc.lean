/-
`mathri_sin_cr_acc`: the correctly rounded binary64 `sin` with the accurate path only (no fast
path), on every input. Axiom: `Mathri.TMD.sin_tmd`.
-/
module

public import Mathri.Sin.F64.CR.FnAcc

@[expose] public section

namespace Mathri.Sin.F64.CR.GenAcc

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64CR where
  fn := c64Fn "mathri_sin_cr_acc"
  theorem_ := "Mathri.Sin.F64.CR.GenAcc.certified"
  sound := c64Fn_spec "mathri_sin_cr_acc"

end Mathri.Sin.F64.CR.GenAcc
