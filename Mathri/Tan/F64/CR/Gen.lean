/-
`mathri_tan_cr`: the correctly rounded binary64 `tan` on every input, in two stages. For
`2^-26 ≤ |x| < 2^30`, a quotient of cheap approximations corrected by the accurate rows, and a rounding
test that is not on the path of the result; where the test fails, and on every other input, the
program with a double-double kernel and the accurate path (`mathri_tan_cr_dd`).
Axiom: `Mathri.TMD.tan_tmd`.
-/
module

public import Mathri.Tan.F64.CR.GenDd
public import Mathri.Tan.F64.CR.QuickFn
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Tan.F64.CR.Gen

open Mathri.Tan Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64CR where
  fn := tqFn "mathri_tan_cr" Mathri.Sin.F64.TableData.T.ws "tan_cr_stage2" GenDd.certified.fn
  theorem_ := "Mathri.Tan.F64.CR.Gen.certified"
  sound := tqFn_spec _ _ GenDd.certified.sound Mathri.Sin.F64.TableData.T_ok d1TabCR_ok T_rot

end Mathri.Tan.F64.CR.Gen
