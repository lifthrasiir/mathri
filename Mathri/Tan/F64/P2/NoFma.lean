/-
`mathri_tan_p2` without FMA. Below `2^11` it runs the reduction of `Mathri.Sin.F64.NoFma.Short` and the
kernel of `Mathri.Tan.F64.P2.NoFma.Short`; any other input goes to `mathri_tan_p2_nf_full`: Cody–Waite
without FMA (`nfCWF`) below 64, Payne–Hanek without FMA above, and the faithful kernel `nfKer` at the
table entries `k` and `k + 64`, divided once, within `2^2` ulps, with no axiom.
-/
module

public import Mathri.Tan.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData
public import Mathri.Tan.F64.P2.NoFma.Short
public import Mathri.Sin.F64.ShortTable

@[expose] public section

namespace Mathri.Tan.F64.P2.NoFma

open Mathri.Sin Mathri.Tan Mathri.NoFma Mathri.Sin.F64.TableData

/-- Any other input: `mathri_tan_p2_nf_full`, on the whole range. -/
def full : CertifiedTan64 where
  fn := nfCTanFn "mathri_tan_p2_nf_full" "tan_p2_nf_kernel" "sin_nf_kernel" nfCWIR (nfKerIR T.ws)
  p := 2
  theorem_ := "Mathri.Tan.F64.P2.NoFma.full"
  sound := nfCTanFn_spec (fun hk => nfCWIR_eval hk) nfCW_ok (nfKerIR_eval T.ws) (nfKer_rel T_ok)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    "mathri_tan_p2_nf_full" "tan_p2_nf_kernel" "sin_nf_kernel"

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := shnFn "mathri_tan_p2" 0x3e50000000000000#64 0#32 "tan_p2_nfs_kernel"
    (shn0IR T.ws shn2TanE) "tan_p2_nf_full" full.fn
  p := 2
  theorem_ := "Mathri.Tan.F64.P2.NoFma.certified"
  sound := by
    rw [funext (shnFn_run (shn2Tan_eval T.ws) _ _ _ _ _ _)]
    exact shnTan_spec (shn2Tan_ok T_sh) full.sound

end Mathri.Tan.F64.P2.NoFma
