/-
`mathri_sin_in`: a strict enclosure of the binary64 `sin` on every input, the base of
`mathri_sin_cr` in the directed rounding modes. The fast path of `mathri_sin_cr` with a test that
needs no table-maker's dilemma, and its accurate path truncating; without FMA (`inNoFma`), the
accurate path alone. Axiom: `Mathri.TMD.sin_in_tmd`.
-/
module

public import Mathri.Sin.F64.IN.Fn
public import Mathri.Sin.Spec

@[expose] public section

namespace Mathri.Sin.F64.IN.Gen

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64In where
  fn := s64InFn "mathri_sin_in"
  theorem_ := "Mathri.Sin.F64.IN.Gen.certified"
  sound := s64InFn_spec "mathri_sin_in"

set_option compiler.extract_closed false in
/-- The FMA-free variant: the accurate path alone, which has no FMA. -/
def inNoFma : CertifiedSin64In where
  fn := s64InNfFn "mathri_sin_in"
  theorem_ := "Mathri.Sin.F64.IN.Gen.inNoFma"
  sound := s64InNfFn_spec "mathri_sin_in"

end Mathri.Sin.F64.IN.Gen
