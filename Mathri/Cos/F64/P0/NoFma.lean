/-
`mathri_cos_p0` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of `Mathri.Sin.F64.P0.NoFma.Short` at the row `k + 64`; any other input goes to
`mathri_cos_p0_nf_full`: Cody–Waite without FMA (`nfCWF`) below 64, Payne–Hanek without FMA above, and the
faithful kernel `nfKer` at the table entry `k + 64`, within one ulp, with no axiom.
-/
module

public import Mathri.Cos.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.P0.NoFma.Short
public import Mathri.Sin.F64.ShortTable
import Mathri.Cos.F64.NoFma.Short

@[expose] public section

namespace Mathri.Cos.F64.P0.NoFma

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_cos_p0_nf_full`, on the whole range. -/
def full : CertifiedCos64 where
  fn := nfCCosFn "mathri_cos_p0_nf_full" (nfCWIR (kerCallAt "sin_nf_kernel" (nfKerIR T.ws) 64#32))
    (kerCallAt "sin_nf_kernel" (nfKerIR T.ws) 64#32)
  p := 0
  theorem_ := "Mathri.Cos.F64.P0.NoFma.full"
  sound := nfCCosFn_spec (nfCWIR_eval (kerCallAt_eval _ _ (nfKerIR_eval T.ws)))
    (kerCallAt_eval _ _ (nfKerIR_eval T.ws)) nfCW_ok (nfKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_cos_p0_nf_full"

/-- The certified function. -/
def certified : CertifiedCos64 where
  fn := shnFn "mathri_cos_p0" 0x3e40000000000000#64 64#32 "sin_p0_nfs_kernel"
    (shn0IR T.ws shn0RowE) "cos_p0_nf_full" full.fn
  p := 0
  theorem_ := "Mathri.Cos.F64.P0.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn0KerIR_eval T.ws) _ _ _ _ _ _)]
    exact shnCos_spec (shn0Ker_ok T_sh) full.sound

end Mathri.Cos.F64.P0.NoFma
