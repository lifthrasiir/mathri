/-
`mathri_tan_cr`: the correctly rounded binary64 `tan` on every input, in two stages. For
`2^-26 ≤ |x| < 2^30`, a quotient of cheap approximations corrected by the accurate rows, and a rounding
test that is not on the path of the result; from `2^30` up the same kernel on another reduction
(`Mathri.Tan.tanCRwFn`); where the test fails, the program with a double-double kernel and the accurate
path (`mathri_tan_cr_dd`).
Axiom: `Mathri.TMD.tan_tmd`.
-/
module

public import Mathri.Tan.F64.CR.GenDd
public import Mathri.Tan.F64.CR.Wide
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Tan.F64.CR.Gen

open Mathri.Tan Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedTan64CR where
  fn := tanCRvFn false Mathri.Sin.F64.TableData.T.ws "mathri_tan_cr" "tan_cr_stage2" "tan_cr_wide" GenDd.certified.fn
  theorem_ := "Mathri.Tan.F64.CR.Gen.certified"
  sound := tanCRvFn_spec false Mathri.Sin.F64.TableData.T_ok d1TabCR_ok T_rot GenDd.certified.sound _ _ _

end Mathri.Tan.F64.CR.Gen
