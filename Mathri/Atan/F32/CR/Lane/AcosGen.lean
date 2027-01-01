/-
`mathri_acosf_cr` with FMA in SPMD code (docs/atanf.md, "One path"): one path for every input
(`Mathri.Atan.Lane.acosIR`). Correctly rounded in every rounding mode under `Mathri.TMD.acosf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.Lane.Arc
import Mathri.Atan.F32.CR.Lane.Run.Nearest
import Mathri.Atan.F32.CR.Lane.Run.NearestAway
import Mathri.Atan.F32.CR.Lane.Run.Down
import Mathri.Atan.F32.CR.Lane.Run.Up
import Mathri.Atan.F32.CR.Lane.Run.TowardZero
import Mathri.Atan.F32.CR.Lane.Run.Away

@[expose] public section

namespace Mathri.Atan.F32.CR.Lane.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atan.Lane FloatLib.Floats

/-- `mathri_acosf_cr`. -/
def fn : Fn1 := ⟨"mathri_acosf_cr", laneIR (acosIR coefAc)⟩

theorem fn_runM (m : Mode) : fn.runM m = laneF m (acosL m coefAc) :=
  funext fun x => laneIR_evalM m (acosIR_evalM m coefAc) x

private theorem run (m : Mode) : ∀ i < 4, nearPos m (acosL m coefAc)
    ((Mathri.TMD.acosfCellNear.drop (i * 10)).take 10) = true := by
  cases m with
  | nearest =>
    intro i hi
    interval_cases i
    · exact Run.Nearest.acos0
    · exact Run.Nearest.acos1
    · exact Run.Nearest.acos2
    · exact Run.Nearest.acos3
  | nearestAway =>
    intro i hi
    interval_cases i
    · exact Run.NearestAway.acos0
    · exact Run.NearestAway.acos1
    · exact Run.NearestAway.acos2
    · exact Run.NearestAway.acos3
  | down =>
    intro i hi
    interval_cases i
    · exact Run.Down.acos0
    · exact Run.Down.acos1
    · exact Run.Down.acos2
    · exact Run.Down.acos3
  | up =>
    intro i hi
    interval_cases i
    · exact Run.Up.acos0
    · exact Run.Up.acos1
    · exact Run.Up.acos2
    · exact Run.Up.acos3
  | towardZero =>
    intro i hi
    interval_cases i
    · exact Run.TowardZero.acos0
    · exact Run.TowardZero.acos1
    · exact Run.TowardZero.acos2
    · exact Run.TowardZero.acos3
  | away =>
    intro i hi
    interval_cases i
    · exact Run.Away.acos0
    · exact Run.Away.acos1
    · exact Run.Away.acos2
    · exact Run.Away.acos3

/-- **`mathri_acosf_cr` is correctly rounded in every rounding mode**, under `Mathri.TMD.acosf_cell`. -/
theorem spec (m : Mode) : AcosSpec32RM m (fn.runM m) := by
  rw [fn_runM]
  exact acos_spec m (nearPos_pieces 4 (by decide +kernel) (run m))

/-- `mathri_acosf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcosfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.Lane.AcosGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ acosSpec32CR_of_RM (spec .nearest)

end Mathri.Atan.F32.CR.Lane.AcosGen
