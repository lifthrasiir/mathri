/-
`mathri_tan_in`: a strict enclosure of the binary64 `tan` on every input, the base of
`mathri_tan_cr` in the directed rounding modes. The pair kernel and quotient of `mathri_tan_cr` with
a test that needs no table-maker's dilemma, and its accurate path truncating; without FMA
(`inNoFma`), the same with the reduction, pair kernel and quotient without FMA. Axiom: `Mathri.TMD.tan_in_tmd`.
-/
module

public import Mathri.Tan.F64.IN.NoFma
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
/-- The FMA-free variant (`nfT64InFn`). -/
def inNoFma : CertifiedTan64In where
  fn := nfT64InFn "mathri_tan_in"
  theorem_ := "Mathri.Tan.F64.IN.Gen.inNoFma"
  sound := nfT64InFn_spec "mathri_tan_in"

end Mathri.Tan.F64.IN.Gen
