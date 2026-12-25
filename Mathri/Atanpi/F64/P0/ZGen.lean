/-
`mathri_atanpi_p0` with FMA: the core `Mathri.Atanpi.ap64W` on `2^-80 ≤ |x| < 2^54`, in SPMD code the
core `ap64U` (`p0V`), faithful, and `x/RN(π)`, `±1/2` or NaN elsewhere (`Mathri.Atanpi.atanpiOutIR`).
No axiom.
-/
module

public import Mathri.Atan.F64.P0.Data
public import Mathri.Atan.F64.P0.Inst
public import Mathri.Atanpi.F64.P0.Spec
public import Mathri.Atanpi.F64.P0.ZKerF
import Mathri.Atanpi.F64.P0.Spec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.ZGen

open Mathri.IR Mathri.Atan Mathri.Atanpi

/-- `mathri_atanpi_p0` with FMA. -/
def p0 : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p0", quickOddIR 0x3af0000000000000#64 0x0860000000000000#64
    (ap64WIR F64.CR.ZData.Th F64.CR.ZData.Tl) (atanpiOutIR 0x3af0000000000000#64)⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.ZGen.p0"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => ap64WIR_eval pool _ _ a ρ) (atanpiOut_eval F64.P0.Data.W (by decide) (by decide))]
    exact quickAtanpi_spec (by decide) (by decide) ap64W_ok
      (atp64F_faithful Mathri.Atan.F64.P0.Inst.ker)

/-- The SPMD `mathri_atanpi_p0` with FMA. -/
def p0V : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p0", quickOddIR 0x3af0000000000000#64 0x0860000000000000#64
    (ap64UIR F64.CR.ZData.Th F64.CR.ZData.Tl) (atanpiOutIR 0x3af0000000000000#64)⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.ZGen.p0V"
  sound := by
    rw [quickOddIR_eval (fun pool a ρ => ap64UIR_eval pool _ _ a ρ) (atanpiOut_eval F64.P0.Data.W (by decide) (by decide))]
    exact quickAtanpi_spec (by decide) (by decide) ap64U_ok
      (atp64F_faithful Mathri.Atan.F64.P0.Inst.ker)

end Mathri.Atanpi.F64.P0.ZGen
