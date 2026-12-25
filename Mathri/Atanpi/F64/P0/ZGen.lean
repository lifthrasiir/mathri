/-
`mathri_atanpi_p0` with FMA: the core `Mathri.Atanpi.ap64Q` on `2^-27 ≤ |x| < 255`, faithful, and the
double-double program of `Mathri.Atanpi.F64.P0.Gen`, called cold, elsewhere. No axiom.
-/
module

public import Mathri.Atanpi.F64.P0.Gen
public import Mathri.Atanpi.F64.P0.ZKerF

@[expose] public section

namespace Mathri.Atanpi.F64.P0.ZGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_atanpi_p0` with FMA. -/
def p0 : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p0", quickOddIR 0x3e40000000000000#64 0x022fe00000000000#64
    (ap64QIR F64.CR.ZData.Th F64.CR.ZData.Tl) "atanpi_p0_rest" Gen.p0.fn.body⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.ZGen.p0"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => ap64QIR_eval pool _ _ a ρ)]
    exact quickAtanpi_spec (by decide) (by decide) ap64Q_ok Gen.p0.sound

end Mathri.Atanpi.F64.P0.ZGen
