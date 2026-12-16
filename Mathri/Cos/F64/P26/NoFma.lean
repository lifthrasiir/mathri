/-
`mathri_cos_p26` without FMA: the short Cody–Waite without FMA (`nfCWF5`) below 128, Payne–Hanek
without FMA above, and the kernel `d5nKer` at the table entry `k + 64`, within `2^26` ulps, with no
axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.P26.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Cos.F64.P26.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p26" (nfCW5IR (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32))
    (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32)
  p := 26
  theorem_ := "Mathri.Cos.F64.P26.NoFma.certified"
  sound := nfCCosFn_spec (nfCW5IR_eval (kerCallAt_eval _ _ (d5nKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (d5nKerIR_eval T.ws)) nfCW5_ok (d5nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p26"

end Mathri.Cos.F64.P26.NoFma
