/-
`mathri_asinpi_p0` and `mathri_acospi_p0` without FMA: the reduction and the shells of the ones with FMA
(`Mathri.Atanpi.F64.P0.AsinArcGen`, `AcosArcGen`) around the kernel `Mathri.Atanpi.akN`, whose head product is
of factors of 26 and 27 bits, exact. Faithful, with no axiom.
-/
module

public import Mathri.Atanpi.F64.P0.NoFma.ArcFn
public import Mathri.Atanpi.F64.P0.NoFma.AsinPoly
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.P0.AsinSpec
import Mathri.Atanpi.F64.P0.NoFma.ArcKer

@[expose] public section

namespace Mathri.Atanpi.F64.P0.NoFma

open Mathri.IR Mathri.Atan Mathri.Atanpi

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
