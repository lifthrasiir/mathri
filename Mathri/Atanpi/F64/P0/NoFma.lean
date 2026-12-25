/-
`mathri_atanpi_p0`, `mathri_asinpi_p0` and `mathri_acospi_p0` without FMA, faithful, with no axiom, in the
shells of the ones with FMA: `atanpi` around `Mathri.Atanpi.atanN` on `2^-60 ≤ |x| < 2^54`; `asinpi` and
`acospi` with the reduction of the ones with FMA (`Mathri.Atanpi.F64.P0.AsinArcGen`, `AcosArcGen`) around the
kernel `Mathri.Atanpi.akN`. Their head products are of factors of 26 and 27 bits, exact.
-/
module

public import Mathri.Atanpi.F64.P0.NoFma.ArcFn
public import Mathri.Atanpi.F64.CR.ZData
public import Mathri.Atanpi.F64.P0.NoFma.AsinPoly
public import Mathri.Atanpi.F64.P0.NoFma.AtanFn
import Mathri.Atan.F64.P0.Data
import Mathri.Atan.F64.P0.Inst
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.P0.AsinSpec
import Mathri.Atanpi.F64.P0.NoFma.ArcKer
import Mathri.Atanpi.F64.P0.NoFma.AtanKer
import Mathri.Atanpi.F64.P0.Spec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.NoFma

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_atanpi_p0` without FMA. -/
def atanpi_p0 : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p0", quickOddIR 0x3c30000000000000#64 0x0720000000000000#64
    (atanNIR F64.CR.ZData.Th F64.CR.ZData.Tl) (atanpiOutIR 0x3c30000000000000#64)⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.NoFma.atanpi_p0"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => atanNIR_eval pool _ _ a ρ)
      (atanpiOut_eval Mathri.Atan.F64.P0.Data.W (by decide) (by decide))]
    exact quickAtanpi_spec (by decide) (by decide) atanN_ok (atp64F_faithful Mathri.Atan.F64.P0.Inst.ker)

/-- `mathri_asinpi_p0` without FMA. -/
def asinpi_p0 : CertifiedAsinpi where
  fn := ⟨"mathri_asinpi_p0", quickOddIR 0x3e50000000000000#64 0x01a0000000000000#64
    (asinpiArcNIR AsinPoly.peB "asinpi_p0_poly_nf") asinpiOutIR⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.NoFma.asinpi_p0"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => asinpiArcNIR_eval AsinPoly.peB_eval _ a ρ) asinpiOut_eval]
    exact quickAsinpi_spec (by decide) (by decide)
      (asinpiArcW_ok sqOK_nofma (by norm_num) (by norm_num)
        (akN_ok p0n_gok (by norm_num) (by norm_num) (by norm_num))
        (arcFin_faith (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) asp64F_faithful

/-- `mathri_acospi_p0` without FMA. -/
def acospi_p0 : CertifiedAcospi where
  fn := ⟨"mathri_acospi_p0", quickAcospiIR (acospiArcNIR AsinPoly.peB "acospi_p0_poly_nf")⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.NoFma.acospi_p0"
  sound := by
    rw [quickAcospiIR_eval (fun pool a x ρ => acospiArcNIR_eval AsinPoly.peB_eval _ a x ρ)]
    exact quickAcospiW_spec sqOK_nofma (by norm_num) (by norm_num)
      (akN_ok p0n_gok (by norm_num) (by norm_num) (by norm_num))
      (arcFin_faith (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Mathri.Atanpi.F64.P0.NoFma
