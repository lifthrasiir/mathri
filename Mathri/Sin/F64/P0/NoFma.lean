/-
`mathri_sin_p0` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of `Mathri.Sin.F64.P0.NoFma.Short`; any other input goes to `mathri_sin_p0_nf_full`: Cody–Waite
without FMA (`nfCWF`) below 64, Payne–Hanek without FMA above, and the faithful kernel `nfKer`, within
one ulp, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.P0.NoFma.Short
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Sin.F64.P0.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_sin_p0_nf_full`, on the whole range. -/
def full : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p0_nf_full" (nfCWIR (kerCall "sin_nf_kernel" (nfKerIR T.ws)))
    (kerCall "sin_nf_kernel" (nfKerIR T.ws))
  p := 0
  theorem_ := "Mathri.Sin.F64.P0.NoFma.full"
  sound := nfCFn_spec (nfCWIR_eval (kerCall_eval _ (nfKerIR_eval T.ws)))
    (kerCall_eval _ (nfKerIR_eval T.ws)) nfCW_ok (nfKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p0_nf_full"

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := shnFn "mathri_sin_p0" 0x3e50000000000000#64 0#32 "sin_p0_nfs_kernel"
    (shn0IR T.ws shn0RowE) "sin_p0_nf_full" full.fn
  p := 0
  theorem_ := "Mathri.Sin.F64.P0.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn0KerIR_eval T.ws) _ _ _ _ _ _)]
    exact shnSin_spec (shn0Ker_ok T_sh) full.sound

end Mathri.Sin.F64.P0.NoFma
