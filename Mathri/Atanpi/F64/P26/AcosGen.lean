/-
`mathri_acospi_p26` with FMA: on `2^-55 ≤ |x| < 1` the core `Mathri.Atanpi.acospiArc` with
one FMA, `Mathri.Atanpi.akF`, on a polynomial of degree 6,
within `2^26` ulp; elsewhere the program of
`Mathri.Atanpi.F64.P0.AcosGen`, called cold. No axiom.
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P0.AcosGen
public import Mathri.Atanpi.F64.P26.AsinPoly
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P26.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_acospi_p26` with FMA. -/
def p26 : CertifiedAcospi where
  fn := ⟨"mathri_acospi_p26", quickAcospiIR (acospiArcFIR false P26.AsinPoly.peB "acospi_p26_poly") "acospi_p0_rest" P0.AcosGen.p0.fn.body⟩
  p := 26
  theorem_ := "Mathri.Atanpi.F64.P26.AcosGen.p26"
  sound := by
    rw [quickAcospiIR_eval (fun pool a x ρ => acospiArcFIR_eval P26.AsinPoly.peB_eval false _ a x ρ)]
    exact quickAcospi_spec (akF_ok p26_fok (by norm_num) (by norm_num) (by norm_num))
      (arcFin_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (acospiSpec64_mono (by norm_num) P0.AcosGen.p0.sound)

end Mathri.Atanpi.F64.P26.AcosGen
