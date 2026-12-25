/-
`mathri_tan_in`: a strict enclosure of the binary64 `tan` on every input, the base of `mathri_tan_cr` in the
directed rounding modes. It is the kernel of the first stage of `mathri_tan_cr` with the neighbour test (`Mathri.Tan.tqInFn`);
where the test fails, and on every other input, `full`: the double-double kernel of `mathri_tan_cr_dd` with a
test that needs no table-maker's dilemma, then its accurate path truncating; without FMA (`inNoFma`), the same in stages, on the pair kernel and quotient without FMA (`t64InNfFn`).
Axiom: `Mathri.TMD.tan_in_tmd`, for `full` alone.
-/
module

public import Mathri.Tan.F64.IN.NoFma.Fn
public import Mathri.Tan.F64.CR.QuickUse
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Tan.Spec

@[expose] public section

namespace Mathri.Tan.F64.IN.Gen

open Mathri.Sin Mathri.Tan

set_option compiler.extract_closed false in
/-- The slow path: a whole program. -/
def full : CertifiedTan64In where
  fn := t64InFn "mathri_tan_in_full"
  theorem_ := "Mathri.Tan.F64.IN.Gen.full"
  sound := t64InFn_spec "mathri_tan_in_full"

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64In where
  fn := tqInFn "mathri_tan_in" Mathri.Sin.F64.TableData.T.ws "tan_in_full" full.fn
  theorem_ := "Mathri.Tan.F64.IN.Gen.certified"
  sound := tqInFn_spec Mathri.Sin.F64.TableData.T_ok d1TabCR_ok T_rot full.sound _ _

set_option compiler.extract_closed false in
/-- The FMA-free variant (`t64InNfFn`). -/
def inNoFma : CertifiedTan64In where
  fn := t64InNfFn "mathri_tan_in"
  theorem_ := "Mathri.Tan.F64.IN.Gen.inNoFma"
  sound := t64InNfFn_spec "mathri_tan_in"

end Mathri.Tan.F64.IN.Gen
