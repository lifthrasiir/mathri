/-
`mathri_atanpi_p27` with FMA: the core `Mathri.Atanpi.foldK` on `2^-80 ≤ |x| < 2^54`, one division and
one polynomial, within `2^27` ulp; elsewhere `x/RN(π)`, `±1/2` or NaN (`Mathri.Atanpi.atanpiOutIR`).
No axiom.
-/
module

public import Mathri.Atanpi.F64.P27.Fold
import Mathri.Atan.F64.P0.Data
import Mathri.Atan.F64.P0.Inst
import Mathri.Atanpi.F64.P0.Spec

@[expose] public section

namespace Mathri.Atanpi.F64.P27.Gen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_atanpi_p27` with FMA. -/
def p27 : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p27", quickOddIR 0x3af0000000000000#64 0x0860000000000000#64
    (foldKIR AtanPoly.peB "atanpi_p27_poly") atanpiOutIR⟩
  p := 27
  theorem_ := "Mathri.Atanpi.F64.P27.Gen.p27"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => foldKIR_eval AtanPoly.peB_eval pool _ a ρ)
      (atanpiOut_eval F64.P0.Data.W)]
    exact quickAtanpi_spec (by decide) (by decide) foldK_ok
      (atanpiSpec64_mono (by norm_num) (atp64F_faithful Mathri.Atan.F64.P0.Inst.ker))

end Mathri.Atanpi.F64.P27.Gen
