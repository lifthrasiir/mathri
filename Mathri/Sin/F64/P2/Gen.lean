/-
`mathri_sin_p2`: the binary64 `sin`, within 4 ulps, on every input, with no axiom. Below `2^20` it runs the short
reduction and the fast kernel of this accuracy (`Mathri.Sin.F64.Short`), and any other
input goes to `mathri_sin_p2_full`.
-/
module

public import Mathri.Sin.F64.P2.GenFull
public import Mathri.Sin.F64.P2.Short
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Sin.F64.P2.Gen

open Mathri.Sin Mathri.Sin Mathri.Sin.F64 Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := shFn "mathri_sin_p2" 0x3e50000000000000#64 0#32 "sin_p2_short_kernel" (sh2KerIR T.ws) "sin_p2_full"
    P2.GenFull.certified.fn
  p := 2
  theorem_ := "Mathri.Sin.F64.P2.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh2KerIR_eval T.ws) _ _ _ _ _ _)]
    exact shSin_spec (sh2Ker_ok T_sh) P2.GenFull.certified.sound

end Mathri.Sin.F64.P2.Gen
