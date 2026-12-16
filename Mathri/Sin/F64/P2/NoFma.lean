/-
`mathri_sin_p2` without FMA: Cody–Waite without FMA (`nfCWF`) below 128, Payne–Hanek without FMA
above, and the kernel `d2nKer`, within `2^2` ulps, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.P2.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Sin.F64.P2.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p2" (nfCWIR (kerCall "sin_p2_nf_kernel" (d2nKerIR T.ws)))
    (kerCall "sin_p2_nf_kernel" (d2nKerIR T.ws))
  p := 2
  theorem_ := "Mathri.Sin.F64.P2.NoFma.certified"
  sound := nfCFn_spec (nfCWIR_eval (kerCall_eval _ (d2nKerIR_eval T.ws)))
    (kerCall_eval _ (d2nKerIR_eval T.ws)) nfCW_ok (d2nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p2"

end Mathri.Sin.F64.P2.NoFma
