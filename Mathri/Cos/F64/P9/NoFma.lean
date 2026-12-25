/-
`mathri_cos_p9` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of this accuracy (`Mathri.Sin.F64.NoFma.ShortLow`) at the row `k + 64`; any other input goes to
`mathri_cos_p9_nf_full`: the short Cody–Waite without FMA (`nfCWF5`) below 64, Payne–Hanek without FMA
above, and the kernel `d3nKer` at the table entry `k + 64`, within `2^9` ulps, with no axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.NoFma.ShortLow
public import Mathri.Sin.F64.ShortTable
import Mathri.Cos.F64.NoFma.Short

@[expose] public section

namespace Mathri.Cos.F64.P9.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_cos_p9_nf_full`, on the whole range. -/
def full : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p9_nf_full" (nfCW5IR (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32))
    (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32)
  p := 9
  theorem_ := "Mathri.Cos.F64.P9.NoFma.full"
  sound := nfCCosFn_spec (nfCW5IR_eval (kerCallAt_eval _ _ (d3nKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (d3nKerIR_eval T.ws)) nfCW5_ok (d3nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p9_nf_full"

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := shnFn "mathri_cos_p9" 0x3e40000000000000#64 64#32 "sin_p9_nfs_kernel"
    (shnLowIR T.ws shn9Sn shn9Cs shnLowSinE) "cos_p9_nf_full" full.fn
  p := 9
  theorem_ := "Mathri.Cos.F64.P9.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn9Sin_eval T.ws) _ _ _ _ _ _)]
    exact shnCos_spec (shn9Ker_ok T_sh) full.sound

end Mathri.Cos.F64.P9.NoFma
