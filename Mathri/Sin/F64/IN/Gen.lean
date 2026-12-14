/-
`mathri_sin_in`: a strict enclosure of the binary64 `sin` on every input, the base of
`mathri_sin_cr` in the directed rounding modes. The fast path of `mathri_sin_cr` with a test that
needs no table-maker's dilemma, and its accurate path truncating; without FMA (`inNoFma`), the
fast path of `mathri_sin_cr` without FMA with the same test. Axiom: `Mathri.TMD.sin_in_tmd`.
-/
module

public import Mathri.Sin.F64.IN.Fn
public import Mathri.Sin.F64.IN.NoFma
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
/-- The FMA-free variant: Payne–Hanek and the kernel of `mathri_sin_cr` without FMA, then the
test of `sin_in`. -/
def inNoFma : CertifiedSin64In where
  fn := Mathri.NoFma.s64InNfFastFn "mathri_sin_in"
  theorem_ := "Mathri.Sin.F64.IN.Gen.inNoFma"
  sound := Mathri.NoFma.s64InNfFastFn_spec "mathri_sin_in"

end Mathri.Sin.F64.IN.Gen
