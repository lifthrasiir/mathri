/-
`mathri_acospi_p2` with FMA: on `2^-55 ≤ |x| < 1` the core `Mathri.Atanpi.acospiArc` with
two FMAs, `Mathri.Atanpi.akH`, on the polynomial of `_p0`: no correction of the square root,
within `2^2` ulp; elsewhere the program of
`Mathri.Atanpi.F64.P0.AcosGen`, called cold. No axiom.
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P0.AcosGen
public import Mathri.Atanpi.F64.P0.AsinPoly
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P2.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_acospi_p2` with FMA. -/
def p2 : CertifiedAcospi where
  fn := ⟨"mathri_acospi_p2", quickAcospiIR (acospiArcFIR true P0.AsinPoly.peB "acospi_p2_poly") "acospi_p0_rest" P0.AcosGen.p0.fn.body⟩
  p := 2
  theorem_ := "Mathri.Atanpi.F64.P2.AcosGen.p2"
  sound := by
    rw [quickAcospiIR_eval (fun pool a x ρ => acospiArcFIR_eval P0.AsinPoly.peB_eval true _ a x ρ)]
    exact quickAcospi_spec (akH_ok p0_gok (by norm_num) (by norm_num) (by norm_num))
      (arcFin_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (acospiSpec64_mono (by norm_num) P0.AcosGen.p0.sound)

end Mathri.Atanpi.F64.P2.AcosGen
