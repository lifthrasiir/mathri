/-
`mathri_asinf_in` and `mathri_acosf_in`: the kernel of `mathri_asinf_cr` and `mathri_acosf_cr` with the
neighbour test (`Mathri.Atan.ArcRow.inFn`), a polynomial below `2^-6` (`Mathri.Atan.F32.IN.Low`), and the programs of `Mathri.Atan.F32.IN.Inst` as the slow
path, which alone need the axioms `Mathri.TMD.asinf_in_tmd` and `acosf_in_tmd`.
-/
module

public import Mathri.Atan.F32.IN.Inst
public import Mathri.Atan.F32.IN.Low
public import Mathri.Atan.F32.IN.Row
public import Mathri.Atan.F32.CR.ArcRow.Rows

@[expose] public section

namespace Mathri.Atan.F32.IN.RowInst

open Mathri.Atan Mathri.Atan.F32.CR.ArcRow

theorem len : Data.T.length = 1024 := by decide +kernel

/-- `mathri_asinf_in`. -/
def asinf_in : CertifiedAsinfIn where
  fn := ArcRow.inFn Data.T none Inst.asinf_in.fn (ArcRow.asinLowIR Inst.asinf_in.fn "asinf_in_full")
     "asinf_in_full" "mathri_asinf_in"
  theorem_ := "Mathri.Atan.F32.IN.RowInst.asinf_in"
  sound := ArcRow.asinIn_spec φ_ok rfl rows len Inst.asinf_in.sound (ArcRow.asinLowIR_eval _ _)
    (ArcRow.asinLow_spec Inst.asinf_in.sound) _ _

/-- `mathri_acosf_in`. -/
def acosf_in : CertifiedAcosfIn where
  fn := ArcRow.inFn Data.T (some φ.H) Inst.acosf_in.fn
    (ArcRow.acosLowIR Inst.acosf_in.fn "acosf_in_full") "acosf_in_full" "mathri_acosf_in"
  theorem_ := "Mathri.Atan.F32.IN.RowInst.acosf_in"
  sound := ArcRow.acosIn_spec φ_ok rfl rows len Inst.acosf_in.sound (ArcRow.acosLowIR_eval _ _)
    (ArcRow.acosLow_spec Inst.acosf_in.sound) _ _

end Mathri.Atan.F32.IN.RowInst
