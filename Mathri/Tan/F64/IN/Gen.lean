/-
`mathri_tan_in`: a strict enclosure of the binary64 `tan` on every input, the base of
`mathri_tan_cr` in the directed rounding modes. The pair kernel and quotient of `mathri_tan_cr` with
a test that needs no table-maker's dilemma, and its accurate path truncating; without FMA
(`inNoFma`), the accurate path alone. Axiom: `Mathri.TMD.tan_in_tmd`.
-/
module

public import Mathri.Tan.F64.IN.Fn
public import Mathri.Tan.Spec

@[expose] public section

namespace Mathri.Tan.F64.IN.Gen

open Mathri.Tan

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64In where
  fn := t64InFn "mathri_tan_in"
  theorem_ := "Mathri.Tan.F64.IN.Gen.certified"
  sound := t64InFn_spec "mathri_tan_in"

set_option compiler.extract_closed false in
/-- The FMA-free variant: the accurate path alone, which has no FMA. -/
def inNoFma : CertifiedTan64In where
  fn := t64InNfFn "mathri_tan_in"
  theorem_ := "Mathri.Tan.F64.IN.Gen.inNoFma"
  sound := t64InNfFn_spec "mathri_tan_in"

end Mathri.Tan.F64.IN.Gen
