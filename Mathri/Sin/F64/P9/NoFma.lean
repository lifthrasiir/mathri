/-
`mathri_sin_p9` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of this accuracy (`Mathri.Sin.F64.NoFma.ShortLow`); any other input goes to `mathri_sin_p9_nf_full`:
the short Cody–Waite without FMA (`nfCWF5`) below 64, Payne–Hanek without FMA above, and the kernel
`d3nKer`, within `2^9` ulps, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.NoFma.ShortLow
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Sin.F64.P9.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_sin_p9_nf_full`, on the whole range. -/
def full : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p9_nf_full" (nfCW5IR (kerCall "sin_p9_nf_kernel" (d3nKerIR T.ws)))
    (kerCall "sin_p9_nf_kernel" (d3nKerIR T.ws))
  p := 9
  theorem_ := "Mathri.Sin.F64.P9.NoFma.full"
  sound := nfCFn_spec (nfCW5IR_eval (kerCall_eval _ (d3nKerIR_eval T.ws)))
    (kerCall_eval _ (d3nKerIR_eval T.ws)) nfCW5_ok (d3nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p9_nf_full"

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := shnFn "mathri_sin_p9" 0x3e50000000000000#64 0#32 "sin_p9_nfs_kernel"
    (shnLowIR T.ws shn9Sn shn9Cs shnLowSinE) "sin_p9_nf_full" full.fn
  p := 9
  theorem_ := "Mathri.Sin.F64.P9.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn9Sin_eval T.ws) _ _ _ _ _ _)]
    exact shnSin_spec (shn9Ker_ok T_sh) full.sound

end Mathri.Sin.F64.P9.NoFma
