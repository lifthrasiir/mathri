/-
`mathri_tan_cr_acc`: the correctly rounded binary64 `tan` with the accurate path only (no fast
path), on every input. Axiom: `Mathri.TMD.tan_tmd`.
-/
import Mathri.Tan.C64CR

namespace Mathri.Gen.MathriTanCRAcc

open Mathri.Tan

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64CR where
  fn := tanAccFn "mathri_tan_cr_acc"
  theorem_ := "Mathri.Gen.MathriTanCRAcc.certified"
  sound := tanAccFn_spec "mathri_tan_cr_acc"

end Mathri.Gen.MathriTanCRAcc
