/-
`mathri_cos_p9` without FMA: the short Cody–Waite without FMA (`nfCWF5`) below 128, Payne–Hanek
without FMA above, and the kernel `d3nKer` at the table entry `k + 64`, within `2^9` ulps, with no
axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Cos.F64.P9.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p9" (nfCW5IR (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32))
    (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32)
  p := 9
  theorem_ := "Mathri.Cos.F64.P9.NoFma.certified"
  sound := nfCCosFn_spec (nfCW5IR_eval (kerCallAt_eval _ _ (d3nKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (d3nKerIR_eval T.ws)) nfCW5_ok (d3nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p9"

end Mathri.Cos.F64.P9.NoFma
