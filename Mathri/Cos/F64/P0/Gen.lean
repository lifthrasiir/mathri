/-
`mathri_cos_p0`: the binary64 `cos`, faithful, on every input, with no axiom. Below `2^20` it runs the short
reduction and the fast kernel of this accuracy (`Mathri.Sin.F64.Short`), the `sin` kernel at the row `k + 64`, and any other
input goes to `mathri_cos_p0_full`.
-/
module

public import Mathri.Cos.F64.P0.GenFull
public import Mathri.Sin.F64.P0.ShortFn
public import Mathri.Sin.F64.ShortTable
import Mathri.Cos.F64.Short
import Mathri.Sin.F64.P0.Short

@[expose] public section

namespace Mathri.Cos.F64.P0.Gen

open Mathri.Sin Mathri.Cos Mathri.Cos.F64 Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := shFn "mathri_cos_p0" 0x3e40000000000000#64 64#32 "sin_p0_short_kernel" (sh0KerIR T.ws) "cos_p0_full"
    P0.GenFull.certified.fn
  p := 0
  theorem_ := "Mathri.Cos.F64.P0.Gen.certified"
  sound := by
    rw [funext (shFn_run (sh0KerIR_eval T.ws) _ _ _ _ _ _)]
    exact shCos_spec (sh0Ker_ok T_sh) (P0.GenFull.certified.sound)

end Mathri.Cos.F64.P0.Gen
