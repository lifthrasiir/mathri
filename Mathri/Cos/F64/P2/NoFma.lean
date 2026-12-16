/-
`mathri_cos_p2` without FMA: Cody–Waite without FMA (`nfCWF`) below 128, Payne–Hanek without FMA
above, and the kernel `d2nKer` at the table entry `k + 64`, within `2^2` ulps, with no axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.P2.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Cos.F64.P2.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p2" (nfCWIR (kerCallAt "sin_p2_nf_kernel" (d2nKerIR T.ws) 64#32))
    (kerCallAt "sin_p2_nf_kernel" (d2nKerIR T.ws) 64#32)
  p := 2
  theorem_ := "Mathri.Cos.F64.P2.NoFma.certified"
  sound := nfCCosFn_spec (nfCWIR_eval (kerCallAt_eval _ _ (d2nKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (d2nKerIR_eval T.ws)) nfCW_ok (d2nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p2"

end Mathri.Cos.F64.P2.NoFma
