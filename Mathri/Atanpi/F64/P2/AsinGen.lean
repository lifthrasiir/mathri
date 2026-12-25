/-
`mathri_asinpi_p2` with FMA: on `2^-26 ≤ |x| < 1` the core `Mathri.Atanpi.asinpiArc` with
two FMAs, `Mathri.Atanpi.akH`, on the polynomial of `_p0`: no correction of the square root,
within `2^2` ulp; elsewhere the program of
`Mathri.Atanpi.F64.P0.AsinGen`, called cold. No axiom.
-/
module

public import Mathri.Atanpi.F64.ArcFn
public import Mathri.Atanpi.F64.P0.AsinGen
public import Mathri.Atanpi.F64.P0.AsinPoly
import Mathri.Atanpi.F64.ArcPoly
import Mathri.Atanpi.F64.ArcSpec

@[expose] public section

namespace Mathri.Atanpi.F64.P2.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_asinpi_p2` with FMA. -/
def p2 : CertifiedAsinpi where
  fn := ⟨"mathri_asinpi_p2", quickOddIR 0x3e50000000000000#64 0x01a0000000000000#64
    (asinpiArcFIR true P0.AsinPoly.peB "asinpi_p2_poly") "asinpi_p0_rest" P0.AsinGen.p0.fn.body⟩
  p := 2
  theorem_ := "Mathri.Atanpi.F64.P2.AsinGen.p2"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => asinpiArcFIR_eval P0.AsinPoly.peB_eval true _ a ρ)]
    exact quickAsinpi_spec (by decide) (by decide)
      (asinpiArc_ok (akH_ok p0_gok (by norm_num) (by norm_num) (by norm_num))
        (arcFin_of (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (asinpiSpec64_mono (by norm_num) P0.AsinGen.p0.sound)

end Mathri.Atanpi.F64.P2.AsinGen
