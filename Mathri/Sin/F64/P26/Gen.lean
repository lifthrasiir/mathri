/-
`mathri_sin_p26`: the binary64 `sin`, within `2^26` ulps, on every input, with no axiom. Below `2^20` it runs the short
reduction and the fast kernel of this accuracy (`Mathri.Sin.F64.Short`), and any other
input goes to `mathri_sin_p26_full`.
-/
module

public import Mathri.Sin.F64.P26.GenFull
public import Mathri.Sin.F64.ShortLow
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Sin.F64.P26.Gen

open Mathri.Sin Mathri.Sin Mathri.Sin.F64 Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := shFn "mathri_sin_p26" 0x3e50000000000000#64 0#32 "sin_p26_short_kernel" (shLowIR T.ws sh26Sn sh26Cs shLowSinE) "sin_p26_full"
    P26.GenFull.certified.fn
  p := 26
  theorem_ := "Mathri.Sin.F64.P26.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh26Sin_eval T.ws) _ _ _ _ _ _)]
    exact shSin_spec (sh26Ker_ok T_sh) P26.GenFull.certified.sound

end Mathri.Sin.F64.P26.Gen
