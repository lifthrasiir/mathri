/-
The slow path of `mathri_tan_p0` with FMA, a whole faithful `tan`: the reductions with FMA of the `sin`
family (Cody–Waite below `2^30`, Payne–Hanek above) and the faithful kernel `fmTanKer` (the FMA-free pair
kernels of `mathri_sin_cr` at the table entries `k` and `k + 64`, divided with one FMA residual), printed once
as the C function `tan_fm_kernel`: within one ulp, with no axiom. The FMA-free program stays
`Mathri.Tan.F64.P0.NoFma.certified`.
-/
module

public import Mathri.Tan.F64.P0.XKer
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Tan.F64.P0.XInst

open Mathri.Sin Mathri.Tan Mathri.NoFma Mathri.IR Mathri.Sin.F64.TableData

/-- The kernel program, printed once as `tan_fm_kernel`. -/
def kerIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  kerCall "tan_fm_kernel" (fmTanKerIR T.ws)

/-- The certified function. -/
def certified : CertifiedTan64 where
  fn := d1Fn "mathri_tan_p0" (d1CWIR kerIR) kerIR
  p := 0
  theorem_ := "Mathri.Tan.F64.P0.XInst.certified"
  sound := by
    have hk : D1KerIR kerIR (fmTanKer (nfCRKP T.ws)) := kerCall_eval _ (fmTanKerIR_eval _)
    rw [funext (d1Fn_run (d1CWIR_eval hk) hk _)]
    exact tanG_spec c64CW_ok (fmTanKer_ok (nfCRKP_ok T_ok d1TabCR_ok)) le_rfl

end Mathri.Tan.F64.P0.XInst
