/-
`mathri_acospi_p0` with FMA: on `2^-55 ≤ |x| < 1` the core `Mathri.Atanpi.acospiArc` with
the kernel `Mathri.Atanpi.akG`: the head product exact, the low parts and the polynomial in one sum, faithful; elsewhere the program of
`Mathri.Atanpi.F64.P0.AcosGen`, called cold. No axiom.
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P0.AcosGen
public import Mathri.Atanpi.F64.P0.AsinPoly
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.AcosArcGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_acospi_p0` with FMA. -/
def p0 : CertifiedAcospi where
  fn := ⟨"mathri_acospi_p0", quickAcospiIR (acospiArcGIR P0.AsinPoly.peB "acospi_p0_poly") "acospi_p0_rest" P0.AcosGen.p0.fn.body⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.AcosArcGen.p0"
  sound := by
    rw [quickAcospiIR_eval (fun pool a x ρ => acospiArcGIR_eval P0.AsinPoly.peB_eval _ a x ρ)]
    exact quickAcospi_spec (akG_ok p0_gok (by norm_num) (by norm_num) (by norm_num))
      (arcFin_faith (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) P0.AcosGen.p0.sound

end Mathri.Atanpi.F64.P0.AcosArcGen
