/-
`mathri_cos_p0` without FMA: Cody–Waite without FMA (`nfCWF`) below 64, Payne–Hanek without FMA
above, and the faithful kernel `nfKer` at the table entry `k + 64`, within one ulp, with no axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Cos.F64.P0.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p0" (nfCWIR (kerCallAt "sin_nf_kernel" (nfKerIR T.ws) 64#32))
    (kerCallAt "sin_nf_kernel" (nfKerIR T.ws) 64#32)
  p := 0
  theorem_ := "Mathri.Cos.F64.P0.NoFma.certified"
  sound := nfCCosFn_spec (nfCWIR_eval (kerCallAt_eval _ _ (nfKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (nfKerIR_eval T.ws)) nfCW_ok (nfKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p0"

end Mathri.Cos.F64.P0.NoFma
