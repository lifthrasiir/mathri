/-
`mathri_sin_p26` without FMA: the short Cody–Waite without FMA (`nfCWF5`) below 128, Payne–Hanek
without FMA above, and the kernel `d5nKer`, within `2^26` ulps, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.P26.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Sin.F64.P26.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p26" (nfCW5IR (kerCall "sin_p26_nf_kernel" (d5nKerIR T.ws)))
    (kerCall "sin_p26_nf_kernel" (d5nKerIR T.ws))
  p := 26
  theorem_ := "Mathri.Sin.F64.P26.NoFma.certified"
  sound := nfCFn_spec (nfCW5IR_eval (kerCall_eval _ (d5nKerIR_eval T.ws)))
    (kerCall_eval _ (d5nKerIR_eval T.ws)) nfCW5_ok (d5nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p26"

end Mathri.Sin.F64.P26.NoFma
