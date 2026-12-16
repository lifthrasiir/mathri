/-
`mathri_tan_p0` without FMA: Cody–Waite without FMA (`nfCWF`) below 64, Payne–Hanek without FMA
above, and the faithful `tan` kernel without FMA (`nfTanKer`: the pair kernels of `mathri_sin_cr`
at the table entries `k` and `k + 64`, divided as double-doubles), within one ulp, with no axiom.
-/
module

public import Mathri.Tan.F64.NoFma.FnCW
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Tan.F64.P0.NoFma

open Mathri.Sin Mathri.Tan Mathri.NoFma Mathri.IR Mathri.Sin.F64.TableData

/-- The kernel program, printed once as `tan_nf_kernel`. -/
def kerIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  kerCall "tan_nf_kernel" (nfTanKerIR T.ws)

set_option maxRecDepth 10000 in
/-- **The program is a `tan` within one ulp**: below 64 the Cody–Waite reduction gives what the
kernel asks of Payne–Hanek (`nfCW_oks`). -/
theorem spec : TanSpec64 (nfCFn "mathri_tan_p0" (nfCWIR kerIR) kerIR).run 0 := by
  have hki : D1KerIR kerIR (nfTanKer (nfCRKP T.ws)) := kerCall_eval _ (nfTanKerIR_eval _)
  have hok : TanNfKerOK (nfTanKer (nfCRKP T.ws)) 0 := nfTanKer_ok (nfCRKP_ok T_ok d1TabCR_ok)
  rw [funext (nfCFn_run (nfCWIR_eval hki) hki _)]
  refine nfCTanG_gen (fun {x} hx hlo hhi hS hC => ?_) hok le_rfl
  obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := nfCW_oks hx (le_trans (by norm_num) hlo) hhi
  exact hok (cw_idx hidx) frh frl hh hl hrh0 hr hred hS hC

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := nfCFn "mathri_tan_p0" (nfCWIR kerIR) kerIR
  p := 0
  theorem_ := "Mathri.Tan.F64.P0.NoFma.certified"
  sound := spec

end Mathri.Tan.F64.P0.NoFma
