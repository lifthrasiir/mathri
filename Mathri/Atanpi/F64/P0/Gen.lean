/-
The binary64 `atanpi_p0` (`Mathri.Atanpi.F64.Fn`) on the `atan` core of
`Mathri.Atan.F64.P0.Data`: `mathri_atanpi_p0`, faithful with no axiom, with FMA and without
(`p0NoFma`).
-/
module

public import Mathri.Atan.F64.P0.Data
public import Mathri.Atan.F64.P0.Inst
public import Mathri.Atanpi.F64.P0.Spec

@[expose] public section

namespace Mathri.Atanpi.F64.P0.Gen

open Mathri.Atan Mathri.Atanpi Mathri.F64 Mathri.Atan.F64.P0.Data

/-- `mathri_atanpi_p0` with FMA. -/
def p0 : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p0", atp64IR true W⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.Gen.p0"
  sound := by
    have h : (⟨"mathri_atanpi_p0", atp64IR true W⟩ : IR.Fn1D).run = atp64F true W :=
      funext (atp64IR_eval true W)
    rw [h]; exact atp64F_faithful Mathri.Atan.F64.P0.Inst.ker

/-- `mathri_atanpi_p0` without FMA. -/
def p0NoFma : CertifiedAtanpi where
  fn := ⟨"mathri_atanpi_p0", atp64IR false W⟩
  p := 0
  theorem_ := "Mathri.Atanpi.F64.P0.Gen.p0NoFma"
  sound := by
    have h : (⟨"mathri_atanpi_p0", atp64IR false W⟩ : IR.Fn1D).run = atp64F false W :=
      funext (atp64IR_eval false W)
    rw [h]; exact atp64F_faithful Mathri.Atan.F64.P0.Inst.ker

end Mathri.Atanpi.F64.P0.Gen
