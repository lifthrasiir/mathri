/-
`mathri_cos_cr_acc`: the correctly rounded binary64 `cos` with the accurate path only (no fast
path), on every input. Axiom: `Mathri.TMD.cos_tmd`.
-/
module

public import Mathri.Cos.F64.CR.Fn

@[expose] public section

namespace Mathri.Cos.F64.CR.GenAcc

open Mathri.Cos

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedCos64CR where
  fn := c64CosAccFn "mathri_cos_cr_acc"
  theorem_ := "Mathri.Cos.F64.CR.GenAcc.certified"
  sound := c64CosAccFn_spec "mathri_cos_cr_acc"

end Mathri.Cos.F64.CR.GenAcc
