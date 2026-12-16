/-
`mathri_sin_p9` without FMA: the short Cody–Waite without FMA (`nfCWF5`) below 128, Payne–Hanek
without FMA above, and the kernel `d3nKer`, within `2^9` ulps, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Sin.F64.P9.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p9" (nfCW5IR (kerCall "sin_p9_nf_kernel" (d3nKerIR T.ws)))
    (kerCall "sin_p9_nf_kernel" (d3nKerIR T.ws))
  p := 9
  theorem_ := "Mathri.Sin.F64.P9.NoFma.certified"
  sound := nfCFn_spec (nfCW5IR_eval (kerCall_eval _ (d3nKerIR_eval T.ws)))
    (kerCall_eval _ (d3nKerIR_eval T.ws)) nfCW5_ok (d3nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p9"

end Mathri.Sin.F64.P9.NoFma
