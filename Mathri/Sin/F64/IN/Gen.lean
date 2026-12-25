/-
`mathri_sin_in`: a strict enclosure of the binary64 `sin` on every input, the base of `mathri_sin_cr` in the
directed rounding modes. It is the kernel of the first stage of `mathri_sin_cr` with the neighbour test (`Mathri.Sin.qkInFn`);
where the test fails, and on every other input, `full`: the double-double kernel of `mathri_sin_cr_dd` with a
test that needs no table-maker's dilemma, then its accurate path truncating; without FMA (`inNoFma`), the fast path of `mathri_sin_cr` without FMA with the test of `full`.
Axiom: `Mathri.TMD.sin_in_tmd`, for `full` alone.
-/
module

public import Mathri.Sin.F64.IN.Fn
public import Mathri.Sin.F64.IN.NoFma
public import Mathri.Sin.F64.IN.Quick
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Sin.Spec

@[expose] public section

namespace Mathri.Sin.F64.IN.Gen

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The slow path: a whole program. -/
def full : CertifiedSin64In where
  fn := s64InFn "mathri_sin_in_full"
  theorem_ := "Mathri.Sin.F64.IN.Gen.full"
  sound := s64InFn_spec "mathri_sin_in_full"

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64In where
  fn := qkInFn "mathri_sin_in" 0x3e50000000000000#64 0#32 Mathri.Sin.F64.TableData.T.ws "sin_in_full" full.fn
  theorem_ := "Mathri.Sin.F64.IN.Gen.certified"
  sound := qkInSin_spec Mathri.Sin.F64.TableData.T_ok d1TabCR_ok full.sound _ _

set_option compiler.extract_closed false in
/-- The FMA-free variant: Payne–Hanek and the kernel of `mathri_sin_cr` without FMA, then the
test of `sin_in`. -/
def inNoFma : CertifiedSin64In where
  fn := Mathri.NoFma.s64InNfFastFn "mathri_sin_in"
  theorem_ := "Mathri.Sin.F64.IN.Gen.inNoFma"
  sound := Mathri.NoFma.s64InNfFastFn_spec "mathri_sin_in"

end Mathri.Sin.F64.IN.Gen
