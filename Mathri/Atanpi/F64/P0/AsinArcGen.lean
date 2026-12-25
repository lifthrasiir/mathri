/-
`mathri_asinpi_p0` with FMA: on `2^-26 ≤ |x| < 1` the core `Mathri.Atanpi.asinpiArc` with
the kernel `Mathri.Atanpi.akG`: the head product exact, the low parts and the polynomial in one sum, faithful; elsewhere
`x/RN(π)`, `±1/2` or NaN (`Mathri.Atanpi.asinpiOutIR`). No axiom.
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P0.AsinPoly
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.P0.AsinSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.AsinArcGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_asinpi_p0` with FMA. -/
def p0 : CertifiedAsinpi where
  fn := ⟨"mathri_asinpi_p0", quickOddIR 0x3e50000000000000#64 0x01a0000000000000#64
    (asinpiArcGIR P0.AsinPoly.peB "asinpi_p0_poly") asinpiOutIR⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.AsinArcGen.p0"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => asinpiArcGIR_eval P0.AsinPoly.peB_eval _ a ρ) asinpiOut_eval]
    exact quickAsinpi_spec (by decide) (by decide)
      (asinpiArc_ok (akG_ok p0_gok (by norm_num) (by norm_num) (by norm_num))
        (arcFin_faith (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) asp64F_faithful

end Mathri.Atanpi.F64.P0.AsinArcGen
