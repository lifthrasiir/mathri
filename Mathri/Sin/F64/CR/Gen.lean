/-
`mathri_sin_cr`: the correctly rounded binary64 `sin` on every input, in two stages. For
`2^-26 ≤ |x| < 2^30`, a kernel with a plain binary64 tail and a rounding test that is not on the path of
the result; on every other input the same kernel after a Payne–Hanek reduction (`Mathri.Sin.farFn`), with a
rounding test too; where a test fails, the program with a double-double kernel and the accurate path
(`mathri_sin_cr_dd`). Axiom: `Mathri.TMD.sin_tmd`.
-/
module

public import Mathri.Sin.F64.CR.GenDd
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.Sin.F64.CR.Far
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Sin.F64.CR.Gen

open Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedSin64CR where
  fn := qkFn "mathri_sin_cr" 0x3e50000000000000#64 0#32 Mathri.Sin.F64.TableData.T.ws "sin_cr_stage2" "sin_cr_far"
    GenDd.certified.fn
    (farFn Mathri.Sin.F64.TableData.T.ws false 0x3e50000000000000#64 "mathri_sin_cr_far" "sin_cr_stage2" GenDd.certified.fn)
  theorem_ := "Mathri.Sin.F64.CR.Gen.certified"
  sound := qkSin_spec _ _ _ GenDd.certified.sound
    (farSin_spec _ _ GenDd.certified.sound Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)
    Mathri.Sin.F64.TableData.T_ok d1TabCR_ok

end Mathri.Sin.F64.CR.Gen
