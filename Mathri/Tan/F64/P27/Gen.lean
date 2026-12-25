/-
`mathri_tan_p27`: the binary64 `tan` within `2^27` ulps, on every input, with no axiom. Below `2^14` it
divides two rows on the polynomials of `mathri_sin_p26` (`Mathri.Tan.F64.Short`), and any other input
goes to `mathri_tan_p2_full`.
-/
module

public import Mathri.Tan.F64.P2.GenFull
public import Mathri.Sin.F64.ShortLow
public import Mathri.Sin.F64.ShortTable
import Mathri.Tan.F64.Short

@[expose] public section

namespace Mathri.Tan.F64.P27.Gen

open Mathri.Sin Mathri.Tan Mathri.Tan.F64 Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := shFn "mathri_tan_p27" 0x3e50000000000000#64 0#32 "tan_p27_kernel" (shLowIR T.ws sh26Sn sh26Cs shLowTanE)
    "tan_p2_full" P2.GenFull.certified.fn
  p := 27
  theorem_ := "Mathri.Tan.F64.P27.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh26Tan_eval T.ws) _ _ _ _ _ _)]
    exact shTan_spec (sh26Tan_ok T_sh) (P2.GenFull.certified.sound.mono (by decide))

end Mathri.Tan.F64.P27.Gen
