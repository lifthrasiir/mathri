/-
`mathri_cos_in`: a strict enclosure of the binary64 `cos` on every input, the base of `mathri_cos_cr` in the
directed rounding modes. It is the kernel of the first stage of `mathri_cos_cr` with the neighbour test (`Mathri.Sin.qkInFn`);
where the test fails, and on every other input, `full`: the double-double kernel of `mathri_cos_cr_dd` with a
test that needs no table-maker's dilemma, then its accurate path truncating; without FMA (`inNoFma`), the stages of `sin_in` without FMA at `k + 64` (`c64CosInNfFn`).
Axiom: `Mathri.TMD.cos_in_tmd`, for `full` alone.
-/
module

public import Mathri.Cos.F64.IN.Fn
public import Mathri.Cos.F64.IN.NoFma.Fn
public import Mathri.Cos.F64.IN.Quick
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Cos.F64.IN.Gen

open Mathri.Sin Mathri.Cos

set_option compiler.extract_closed false in
/-- The slow path: a whole program. -/
def full : CertifiedCos64In where
  fn := c64CosInFn "mathri_cos_in_full"
  theorem_ := "Mathri.Cos.F64.IN.Gen.full"
  sound := c64CosInFn_spec "mathri_cos_in_full"

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedCos64In where
  fn := qkInFn "mathri_cos_in" 0x3e40000000000000#64 64#32 Mathri.Sin.F64.TableData.T.ws "cos_in_full" full.fn
  theorem_ := "Mathri.Cos.F64.IN.Gen.certified"
  sound := qkInCos_spec Mathri.Sin.F64.TableData.T_ok d1TabCR_ok full.sound _ _

set_option compiler.extract_closed false in
/-- The FMA-free variant: `sin_in`'s stages without FMA at `k + 64`. -/
def inNoFma : CertifiedCos64In where
  fn := c64CosInNfFn "mathri_cos_in"
  theorem_ := "Mathri.Cos.F64.IN.Gen.inNoFma"
  sound := c64CosInNfFn_spec "mathri_cos_in"

end Mathri.Cos.F64.IN.Gen
