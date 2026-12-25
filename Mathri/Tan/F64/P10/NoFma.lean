/-
`mathri_tan_p10` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
quotient of two rows on the polynomials of `sin_p9`; any other input goes to `mathri_tan_p10_nf_full`: the
short Cody–Waite without FMA (`nfCWF5`) below 64, Payne–Hanek without FMA above, and the kernel `d3nKer`
at the table entries `k` and `k + 64`, divided once, within `2^10` ulps, with no axiom.
-/
module

public import Mathri.Tan.F64.NoFma.FnCW
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.NoFma.ShortLow
public import Mathri.Sin.F64.ShortTable
import Mathri.Tan.F64.NoFma.Short

@[expose] public section

namespace Mathri.Tan.F64.P10.NoFma

open Mathri.Sin Mathri.Tan Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_tan_p10_nf_full`, on the whole range. -/
def full : CertifiedTan64 where
  fn := nfCTanFn "mathri_tan_p10_nf_full" "tan_p10_nf_kernel" "sin_p9_nf_kernel" nfCW5IR (d3nKerIR T.ws)
  p := 10
  theorem_ := "Mathri.Tan.F64.P10.NoFma.full"
  sound := nfCTanFn_spec (fun hk => nfCW5IR_eval hk) nfCW5_ok (d3nKerIR_eval T.ws) (d3nKer_rel T_ok)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    "mathri_tan_p10_nf_full" "tan_p10_nf_kernel" "sin_p9_nf_kernel"

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := shnFn "mathri_tan_p10" 0x3e50000000000000#64 0#32 "tan_p10_nfs_kernel"
    (shnLowIR T.ws shn9Sn shn9Cs shnLowTanE) "tan_p10_nf_full" full.fn
  p := 10
  theorem_ := "Mathri.Tan.F64.P10.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn9Tan_eval T.ws) _ _ _ _ _ _)]
    exact shnTan_spec (shn9Tan_ok T_sh) full.sound

end Mathri.Tan.F64.P10.NoFma
