/-
`mathri_tan_p2` without FMA: Cody–Waite without FMA (`nfCWF`) below 128, Payne–Hanek without FMA
above, and the faithful kernel `nfKer` at the table entries `k` and `k + 64`, divided once, within
`2^2` ulps, with no axiom.
-/
module

public import Mathri.Tan.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Tan.F64.P2.NoFma

open Mathri.Sin Mathri.Tan Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := nfCTanFn "mathri_tan_p2" "tan_p2_nf_kernel" "sin_nf_kernel" nfCWIR (nfKerIR T.ws)
  p := 2
  theorem_ := "Mathri.Tan.F64.P2.NoFma.certified"
  sound := nfCTanFn_spec (fun hk => nfCWIR_eval hk) nfCW_ok (nfKerIR_eval T.ws) (nfKer_rel T_ok)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    "mathri_tan_p2" "tan_p2_nf_kernel" "sin_nf_kernel"

end Mathri.Tan.F64.P2.NoFma
