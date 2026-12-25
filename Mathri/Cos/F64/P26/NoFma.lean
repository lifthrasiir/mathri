/-
`mathri_cos_p26` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of this accuracy (`Mathri.Sin.F64.NoFma.ShortLow`) at the row `k + 64`; any other input goes to
`mathri_cos_p26_nf_full`: the short Cody–Waite without FMA (`nfCWF5`) below 64, Payne–Hanek without FMA
above, and the kernel `d5nKer` at the table entry `k + 64`, within `2^26` ulps, with no axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.P26.NoFma.Kernel
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.NoFma.ShortLow
public import Mathri.Sin.F64.ShortTable
import Mathri.Cos.F64.NoFma.Short

@[expose] public section

namespace Mathri.Cos.F64.P26.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_cos_p26_nf_full`, on the whole range. -/
def full : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p26_nf_full" (nfCW5IR (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32))
    (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32)
  p := 26
  theorem_ := "Mathri.Cos.F64.P26.NoFma.full"
  sound := nfCCosFn_spec (nfCW5IR_eval (kerCallAt_eval _ _ (d5nKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (d5nKerIR_eval T.ws)) nfCW5_ok (d5nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p26_nf_full"

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := shnFn "mathri_cos_p26" 0x3e40000000000000#64 64#32 "sin_p26_nfs_kernel"
    (shnLowIR T.ws shn26Sn shn26Cs shnLowSinE) "cos_p26_nf_full" full.fn
  p := 26
  theorem_ := "Mathri.Cos.F64.P26.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn26Sin_eval T.ws) _ _ _ _ _ _)]
    exact shnCos_spec (shn26Ker_ok T_sh) full.sound

end Mathri.Cos.F64.P26.NoFma
