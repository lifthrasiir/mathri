/-
`mathri_sin_p9`: the binary64 `sin`, within `2^9` ulps, on every input, with no axiom. Below `2^20` it runs the short
reduction and the fast kernel of this accuracy (`Mathri.Sin.F64.Short`), and any other
input goes to `mathri_sin_p9_full`.
-/
module

public import Mathri.Sin.F64.P9.GenFull
public import Mathri.Sin.F64.ShortLow
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Sin.F64.P9.Gen

open Mathri.Sin Mathri.Sin Mathri.Sin.F64 Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := shFn "mathri_sin_p9" 0x3e50000000000000#64 0#32 "sin_p9_short_kernel" (sh9IR T.ws shLowSinE) "sin_p9_full"
    P9.GenFull.certified.fn
  p := 9
  theorem_ := "Mathri.Sin.F64.P9.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh9Sin_eval T.ws) _ _ _ _ _ _)]
    exact shSin_spec (sh9Ker_ok T_sh) P9.GenFull.certified.sound

end Mathri.Sin.F64.P9.Gen
