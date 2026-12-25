/-
`mathri_tan_p2`: the binary64 `tan` within 4 ulps, on every input, with no axiom. Below `2^20` it divides two
rows on one set of polynomials (`Mathri.Tan.F64.P2.ShortRow`, on the shell of `Mathri.Sin.F64.Short`), and
any other input goes to `mathri_tan_p2_full`.
-/
module

public import Mathri.Tan.F64.P2.GenFull
public import Mathri.Tan.F64.P2.ShortRow
public import Mathri.Sin.F64.ShortTable
import Mathri.Tan.F64.P2.Short

@[expose] public section

namespace Mathri.Tan.F64.P2.Gen

open Mathri.Sin Mathri.Tan Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := shFn "mathri_tan_p2" 0x3e50000000000000#64 0#32 "tan_p2_short_kernel" (sh2TanIR T.ws) "tan_p2_full"
    GenFull.certified.fn
  p := 2
  theorem_ := "Mathri.Tan.F64.P2.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh2TanIR_eval T.ws) _ _ _ _ _ _)]
    exact shTan_spec (sh2Tan_ok T_sh) GenFull.certified.sound

end Mathri.Tan.F64.P2.Gen
