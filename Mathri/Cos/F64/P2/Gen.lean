/-
`mathri_cos_p2`: the binary64 `cos`, within 4 ulps, on every input, with no axiom. Below `2^14` it runs the short
reduction and the fast kernel of this accuracy (`Mathri.Sin.F64.Short`), the `sin` kernel at the row `k + 64`, and any other
input goes to `mathri_cos_p0_full`.
-/
module

public import Mathri.Cos.F64.P0.GenFull
public import Mathri.Sin.F64.P2.Short
public import Mathri.Sin.F64.ShortTable
import Mathri.Cos.F64.Short

@[expose] public section

namespace Mathri.Cos.F64.P2.Gen

open Mathri.Sin Mathri.Cos Mathri.Cos.F64 Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := shFn "mathri_cos_p2" 0x3e40000000000000#64 64#32 "sin_p2_kernel" (sh2KerIR T.ws) "cos_p0_full"
    P0.GenFull.certified.fn
  p := 2
  theorem_ := "Mathri.Cos.F64.P2.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh2KerIR_eval T.ws) _ _ _ _ _ _)]
    exact shCos_spec (sh2Ker_ok T_sh) (P0.GenFull.certified.sound.mono (by decide))

end Mathri.Cos.F64.P2.Gen
