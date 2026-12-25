/-
`mathri_asinpi_p26` with FMA: on `2^-26 ≤ |x| < 1` the core `Mathri.Atanpi.asinpiArc` with
one FMA, `Mathri.Atanpi.akF`, on a polynomial of degree 6,
within `2^26` ulp; elsewhere
`x/RN(π)`, `±1/2` or NaN (`Mathri.Atanpi.asinpiOutIR`). No axiom.
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P26.AsinPoly
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.P0.AsinSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P26.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_asinpi_p26` with FMA. -/
def p26 : CertifiedAsinpi where
  fn := ⟨"mathri_asinpi_p26", quickOddIR 0x3e50000000000000#64 0x01a0000000000000#64
    (asinpiArcFIR false P26.AsinPoly.peB "asinpi_p26_poly") asinpiOutIR⟩
  p := 26
  theorem_ := "Mathri.Atanpi.F64.P26.AsinGen.p26"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => asinpiArcFIR_eval P26.AsinPoly.peB_eval false _ a ρ) asinpiOut_eval]
    exact quickAsinpi_spec (by decide) (by decide)
      (asinpiArc_ok (akF_ok p26_fok (by norm_num) (by norm_num) (by norm_num))
        (arcFin_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (asinpiSpec64_mono (by norm_num) asp64F_faithful)

end Mathri.Atanpi.F64.P26.AsinGen
