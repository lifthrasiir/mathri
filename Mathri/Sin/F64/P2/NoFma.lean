/-
`mathri_sin_p2` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of `Mathri.Sin.F64.P2.NoFma.Short`; any other input goes to `mathri_sin_p2_nf_full`: Cody–Waite
without FMA (`nfCWF`) below 64, Payne–Hanek without FMA above, and the kernel `d2nKer`, within `2^2`
ulps, with no axiom.
-/
module

public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Sin.F64.P2.NoFma.Kernel
public import Mathri.Sin.F64.TableData
public import Mathri.Sin.F64.P2.NoFma.Short
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Sin.F64.P2.NoFma

open Mathri.Sin Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_sin_p2_nf_full`, on the whole range. -/
def full : CertifiedSin64 where
  fn := nfCFn "mathri_sin_p2_nf_full" (nfCWIR (kerCall "sin_p2_nf_kernel" (d2nKerIR T.ws)))
    (kerCall "sin_p2_nf_kernel" (d2nKerIR T.ws))
  p := 2
  theorem_ := "Mathri.Sin.F64.P2.NoFma.full"
  sound := nfCFn_spec (nfCWIR_eval (kerCall_eval _ (d2nKerIR_eval T.ws)))
    (kerCall_eval _ (d2nKerIR_eval T.ws)) nfCW_ok (d2nKer_ok T_ok) (by norm_num) (by norm_num)
    "mathri_sin_p2_nf_full"

/-- The certified function. -/
def certified : CertifiedSin64 where
  fn := shnFn "mathri_sin_p2" 0x3e50000000000000#64 0#32 "sin_p2_nfs_kernel"
    (shn2KerIR T.ws) "sin_p2_nf_full" full.fn
  p := 2
  theorem_ := "Mathri.Sin.F64.P2.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn2KerIR_eval T.ws) _ _ _ _ _ _)]
    exact shnSin_spec (shn2Ker_ok T_sh) full.sound

end Mathri.Sin.F64.P2.NoFma
