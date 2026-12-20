/-
The binary64 `asinpi_p0` (`Mathri.Atanpi.F64.AsinFn`): `mathri_asinpi_p0`, faithful with no axiom,
with FMA (`p0`) and without (`p0NoFma`).
-/
module

public import Mathri.Atanpi.F64.P0.AsinSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.AsinGen

open Mathri.Atanpi

/-- `mathri_asinpi_p0` with FMA. -/
def p0 : CertifiedAsinpi where
  fn := ⟨"mathri_asinpi_p0", asp64IR true⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.AsinGen.p0"
  sound := by rw [asp64IR_run]; exact asp64F_faithful

/-- `mathri_asinpi_p0` without FMA. -/
def p0NoFma : CertifiedAsinpi where
  fn := ⟨"mathri_asinpi_p0", asp64IR false⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.AsinGen.p0NoFma"
  sound := by rw [asp64IR_run]; exact asp64F_faithful

end Mathri.Atanpi.F64.P0.AsinGen
