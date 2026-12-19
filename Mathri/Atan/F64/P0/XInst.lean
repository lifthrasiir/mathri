/-
The binary64 `atan_p0` on the extended table (`Mathri.Atan.atan64XIR`, one division below `255`):
`mathri_atan_p0`, faithful with no axiom, with FMA (the denominator `1 + a·t` one FMA) and without
(`atan_p0NoFma`). The SPMD versions run the same programs.
-/
module

public import Mathri.Atan.F64.P0.Data
public import Mathri.Atan.F64.P0.XSpec

@[expose] public section

namespace Mathri.Atan.F64.P0.XInst

open Mathri.Atan Mathri.F64 Mathri.Atan.F64.P0.Data

/-- `mathri_atan_p0` with FMA. -/
def atan_p0 : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64XIR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.XInst.atan_p0"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64XIR true W⟩ : IR.Fn1D).run = atan64XF true W :=
      funext (atan64XIR_eval W)
    rw [h]; exact atan64XF_faithful inst

/-- `mathri_atan_p0` without FMA. -/
def atan_p0NoFma : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64XIR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.XInst.atan_p0NoFma"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64XIR false W⟩ : IR.Fn1D).run = atan64XF false W :=
      funext (atan64XIR_eval W)
    rw [h]; exact atan64XF_faithful inst

end Mathri.Atan.F64.P0.XInst
