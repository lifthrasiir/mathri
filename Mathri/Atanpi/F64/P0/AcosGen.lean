/-
The binary64 `acospi_p0` (`Mathri.Atanpi.F64.AsinFn`): `mathri_acospi_p0`, faithful with no axiom,
with FMA (`p0`) and without (`p0NoFma`).
-/
module

public import Mathri.Atanpi.F64.P0.AcosSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.AcosGen

open Mathri.Atanpi

/-- `mathri_acospi_p0` with FMA. -/
def p0 : CertifiedAcospi where
  fn := ⟨"mathri_acospi_p0", acp64IR true⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.AcosGen.p0"
  sound := by rw [acp64IR_run]; exact acp64F_faithful

/-- `mathri_acospi_p0` without FMA. -/
def p0NoFma : CertifiedAcospi where
  fn := ⟨"mathri_acospi_p0", acp64IR false⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.AcosGen.p0NoFma"
  sound := by rw [acp64IR_run]; exact acp64F_faithful

end Mathri.Atanpi.F64.P0.AcosGen
