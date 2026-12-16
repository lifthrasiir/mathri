/-
`mathri_sin_p0` without FMA: Cody–Waite without FMA (`nfCWF`) below 64, Payne–Hanek without FMA
above, and the faithful kernel `nfKer`, within one ulp, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Sin.F64.P0.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p0" (nfCWIR (kerCall "sin_nf_kernel" (nfKerIR T.ws)))
    (kerCall "sin_nf_kernel" (nfKerIR T.ws))
  p := 0
  theorem_ := "Mathri.Sin.F64.P0.NoFma.certified"
  sound := nfCFn_spec (nfCWIR_eval (kerCall_eval _ (nfKerIR_eval T.ws)))
    (kerCall_eval _ (nfKerIR_eval T.ws)) nfCW_ok (nfKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p0"

end Mathri.Sin.F64.P0.NoFma
