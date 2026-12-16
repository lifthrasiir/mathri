/-
`mathri_tan_p27` without FMA: the short Cody–Waite without FMA (`nfCWF5`) below 128, Payne–Hanek
without FMA above, and the kernel `d5nKer` at the table entries `k` and `k + 64`, divided once,
within `2^27` ulps, with no axiom.
-/
module

public import Mathri.Tan.F64.NoFma.FnCW
public import Mathri.Sin.F64.P26.NoFma.Kernel
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Tan.F64.P27.NoFma

open Mathri.Sin Mathri.Tan Mathri.NoFma Mathri.Sin.F64.TableData

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := nfCTanFn "mathri_tan_p27" "tan_p27_nf_kernel" "sin_p26_nf_kernel" nfCW5IR (d5nKerIR T.ws)
  p := 27
  theorem_ := "Mathri.Tan.F64.P27.NoFma.certified"
  sound := nfCTanFn_spec (fun hk => nfCW5IR_eval hk) nfCW5_ok (d5nKerIR_eval T.ws) (d5nKer_rel T_ok)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    "mathri_tan_p27" "tan_p27_nf_kernel" "sin_p26_nf_kernel"

end Mathri.Tan.F64.P27.NoFma
