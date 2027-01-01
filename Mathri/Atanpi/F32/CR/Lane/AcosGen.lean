/-
`mathri_acospif_cr` with FMA in SPMD code (docs/acospif.md, "One path"): one path for every input
(`Mathri.Atan.Lane.acosIR`). Correctly rounded in every rounding mode under `Mathri.TMD.acospif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.Lane.Arc
import Mathri.Atanpi.F32.CR.Lane.Run.Nearest
import Mathri.Atanpi.F32.CR.Lane.Run.NearestAway0
import Mathri.Atanpi.F32.CR.Lane.Run.NearestAway1
import Mathri.Atanpi.F32.CR.Lane.Run.NearestAway2
import Mathri.Atanpi.F32.CR.Lane.Run.NearestAway3
import Mathri.Atanpi.F32.CR.Lane.Run.Down
import Mathri.Atanpi.F32.CR.Lane.Run.Up
import Mathri.Atanpi.F32.CR.Lane.Run.TowardZero
import Mathri.Atanpi.F32.CR.Lane.Run.Away

@[expose] public section

namespace Mathri.Atanpi.F32.CR.Lane.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atan.Lane Mathri.Atanpi Mathri.Atanpi.Lane FloatLib.Floats

/-- `mathri_acospif_cr`. -/
def fn : Fn1 := ⟨"mathri_acospif_cr", laneIR (acosIR coefPc)⟩

theorem fn_runM (m : Mode) : fn.runM m = laneF m (acosL m coefPc) :=
  funext fun x => laneIR_evalM m (acosIR_evalM m coefPc) x

private theorem run (m : Mode) : ∀ i < 8, nearPos m (acosL m coefPc)
    ((Mathri.TMD.acospifCellNear.drop (i * 10)).take 10) = true := by
  cases m with
  | nearest =>
    intro i hi
    interval_cases i
    · exact Run.Nearest.acospi0
    · exact Run.Nearest.acospi1
    · exact Run.Nearest.acospi2
    · exact Run.Nearest.acospi3
    · exact Run.Nearest.acospi4
    · exact Run.Nearest.acospi5
    · exact Run.Nearest.acospi6
    · exact Run.Nearest.acospi7
  | nearestAway =>
    intro i hi
    interval_cases i
    · exact Run.NearestAway0.acospi0
    · exact Run.NearestAway1.acospi1
    · exact Run.NearestAway2.acospi2
    · exact Run.NearestAway3.acospi3
    · exact Run.NearestAway0.acospi4
    · exact Run.NearestAway1.acospi5
    · exact Run.NearestAway2.acospi6
    · exact Run.NearestAway3.acospi7
  | down =>
    intro i hi
    interval_cases i
    · exact Run.Down.acospi0
    · exact Run.Down.acospi1
    · exact Run.Down.acospi2
    · exact Run.Down.acospi3
    · exact Run.Down.acospi4
    · exact Run.Down.acospi5
    · exact Run.Down.acospi6
    · exact Run.Down.acospi7
  | up =>
    intro i hi
    interval_cases i
    · exact Run.Up.acospi0
    · exact Run.Up.acospi1
    · exact Run.Up.acospi2
    · exact Run.Up.acospi3
    · exact Run.Up.acospi4
    · exact Run.Up.acospi5
    · exact Run.Up.acospi6
    · exact Run.Up.acospi7
  | towardZero =>
    intro i hi
    interval_cases i
    · exact Run.TowardZero.acospi0
    · exact Run.TowardZero.acospi1
    · exact Run.TowardZero.acospi2
    · exact Run.TowardZero.acospi3
    · exact Run.TowardZero.acospi4
    · exact Run.TowardZero.acospi5
    · exact Run.TowardZero.acospi6
    · exact Run.TowardZero.acospi7
  | away =>
    intro i hi
    interval_cases i
    · exact Run.Away.acospi0
    · exact Run.Away.acospi1
    · exact Run.Away.acospi2
    · exact Run.Away.acospi3
    · exact Run.Away.acospi4
    · exact Run.Away.acospi5
    · exact Run.Away.acospi6
    · exact Run.Away.acospi7

/-- **`mathri_acospif_cr` is correctly rounded in every rounding mode**, under `Mathri.TMD.acospif_cell`. -/
theorem spec (m : Mode) : AcospiSpec32RM m (fn.runM m) := by
  rw [fn_runM]
  exact acospi_spec m (nearPos_pieces 8 (by decide +kernel) (run m))

/-- `mathri_acospif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcospifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.Lane.AcosGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ acospiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.Lane.AcosGen
