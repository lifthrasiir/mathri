/-
`mathri_asinpif_cr` with FMA in SPMD code (docs/asinpif.md, "One path"): one path for every input
(`Mathri.Atan.Lane.asinIR`). Correctly rounded in every rounding mode under `Mathri.TMD.asinpif_cell` (`spec`).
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

namespace Mathri.Atanpi.F32.CR.Lane.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atan.Lane Mathri.Atanpi Mathri.Atanpi.Lane FloatLib.Floats

/-- `mathri_asinpif_cr`. -/
def fn : Fn1 := ⟨"mathri_asinpif_cr", laneIR (asinIR coefP)⟩

theorem fn_runM (m : Mode) : fn.runM m = laneF m (asinL m coefP) :=
  funext fun x => laneIR_evalM m (asinIR_evalM m coefP) x

private theorem run (m : Mode) : ∀ i < 24, nearOdd m (asinL m coefP)
    ((Mathri.TMD.asinpifCellNear.drop (i * 10)).take 10) = true := by
  cases m with
  | nearest =>
    intro i hi
    interval_cases i
    · exact Run.Nearest.asinpi0
    · exact Run.Nearest.asinpi1
    · exact Run.Nearest.asinpi2
    · exact Run.Nearest.asinpi3
    · exact Run.Nearest.asinpi4
    · exact Run.Nearest.asinpi5
    · exact Run.Nearest.asinpi6
    · exact Run.Nearest.asinpi7
    · exact Run.Nearest.asinpi8
    · exact Run.Nearest.asinpi9
    · exact Run.Nearest.asinpi10
    · exact Run.Nearest.asinpi11
    · exact Run.Nearest.asinpi12
    · exact Run.Nearest.asinpi13
    · exact Run.Nearest.asinpi14
    · exact Run.Nearest.asinpi15
    · exact Run.Nearest.asinpi16
    · exact Run.Nearest.asinpi17
    · exact Run.Nearest.asinpi18
    · exact Run.Nearest.asinpi19
    · exact Run.Nearest.asinpi20
    · exact Run.Nearest.asinpi21
    · exact Run.Nearest.asinpi22
    · exact Run.Nearest.asinpi23
  | nearestAway =>
    intro i hi
    interval_cases i
    · exact Run.NearestAway0.asinpi0
    · exact Run.NearestAway1.asinpi1
    · exact Run.NearestAway2.asinpi2
    · exact Run.NearestAway3.asinpi3
    · exact Run.NearestAway0.asinpi4
    · exact Run.NearestAway1.asinpi5
    · exact Run.NearestAway2.asinpi6
    · exact Run.NearestAway3.asinpi7
    · exact Run.NearestAway0.asinpi8
    · exact Run.NearestAway1.asinpi9
    · exact Run.NearestAway2.asinpi10
    · exact Run.NearestAway3.asinpi11
    · exact Run.NearestAway0.asinpi12
    · exact Run.NearestAway1.asinpi13
    · exact Run.NearestAway2.asinpi14
    · exact Run.NearestAway3.asinpi15
    · exact Run.NearestAway0.asinpi16
    · exact Run.NearestAway1.asinpi17
    · exact Run.NearestAway2.asinpi18
    · exact Run.NearestAway3.asinpi19
    · exact Run.NearestAway0.asinpi20
    · exact Run.NearestAway1.asinpi21
    · exact Run.NearestAway2.asinpi22
    · exact Run.NearestAway3.asinpi23
  | down =>
    intro i hi
    interval_cases i
    · exact Run.Down.asinpi0
    · exact Run.Down.asinpi1
    · exact Run.Down.asinpi2
    · exact Run.Down.asinpi3
    · exact Run.Down.asinpi4
    · exact Run.Down.asinpi5
    · exact Run.Down.asinpi6
    · exact Run.Down.asinpi7
    · exact Run.Down.asinpi8
    · exact Run.Down.asinpi9
    · exact Run.Down.asinpi10
    · exact Run.Down.asinpi11
    · exact Run.Down.asinpi12
    · exact Run.Down.asinpi13
    · exact Run.Down.asinpi14
    · exact Run.Down.asinpi15
    · exact Run.Down.asinpi16
    · exact Run.Down.asinpi17
    · exact Run.Down.asinpi18
    · exact Run.Down.asinpi19
    · exact Run.Down.asinpi20
    · exact Run.Down.asinpi21
    · exact Run.Down.asinpi22
    · exact Run.Down.asinpi23
  | up =>
    intro i hi
    interval_cases i
    · exact Run.Up.asinpi0
    · exact Run.Up.asinpi1
    · exact Run.Up.asinpi2
    · exact Run.Up.asinpi3
    · exact Run.Up.asinpi4
    · exact Run.Up.asinpi5
    · exact Run.Up.asinpi6
    · exact Run.Up.asinpi7
    · exact Run.Up.asinpi8
    · exact Run.Up.asinpi9
    · exact Run.Up.asinpi10
    · exact Run.Up.asinpi11
    · exact Run.Up.asinpi12
    · exact Run.Up.asinpi13
    · exact Run.Up.asinpi14
    · exact Run.Up.asinpi15
    · exact Run.Up.asinpi16
    · exact Run.Up.asinpi17
    · exact Run.Up.asinpi18
    · exact Run.Up.asinpi19
    · exact Run.Up.asinpi20
    · exact Run.Up.asinpi21
    · exact Run.Up.asinpi22
    · exact Run.Up.asinpi23
  | towardZero =>
    intro i hi
    interval_cases i
    · exact Run.TowardZero.asinpi0
    · exact Run.TowardZero.asinpi1
    · exact Run.TowardZero.asinpi2
    · exact Run.TowardZero.asinpi3
    · exact Run.TowardZero.asinpi4
    · exact Run.TowardZero.asinpi5
    · exact Run.TowardZero.asinpi6
    · exact Run.TowardZero.asinpi7
    · exact Run.TowardZero.asinpi8
    · exact Run.TowardZero.asinpi9
    · exact Run.TowardZero.asinpi10
    · exact Run.TowardZero.asinpi11
    · exact Run.TowardZero.asinpi12
    · exact Run.TowardZero.asinpi13
    · exact Run.TowardZero.asinpi14
    · exact Run.TowardZero.asinpi15
    · exact Run.TowardZero.asinpi16
    · exact Run.TowardZero.asinpi17
    · exact Run.TowardZero.asinpi18
    · exact Run.TowardZero.asinpi19
    · exact Run.TowardZero.asinpi20
    · exact Run.TowardZero.asinpi21
    · exact Run.TowardZero.asinpi22
    · exact Run.TowardZero.asinpi23
  | away =>
    intro i hi
    interval_cases i
    · exact Run.Away.asinpi0
    · exact Run.Away.asinpi1
    · exact Run.Away.asinpi2
    · exact Run.Away.asinpi3
    · exact Run.Away.asinpi4
    · exact Run.Away.asinpi5
    · exact Run.Away.asinpi6
    · exact Run.Away.asinpi7
    · exact Run.Away.asinpi8
    · exact Run.Away.asinpi9
    · exact Run.Away.asinpi10
    · exact Run.Away.asinpi11
    · exact Run.Away.asinpi12
    · exact Run.Away.asinpi13
    · exact Run.Away.asinpi14
    · exact Run.Away.asinpi15
    · exact Run.Away.asinpi16
    · exact Run.Away.asinpi17
    · exact Run.Away.asinpi18
    · exact Run.Away.asinpi19
    · exact Run.Away.asinpi20
    · exact Run.Away.asinpi21
    · exact Run.Away.asinpi22
    · exact Run.Away.asinpi23

/-- **`mathri_asinpif_cr` is correctly rounded in every rounding mode**, under `Mathri.TMD.asinpif_cell`. -/
theorem spec (m : Mode) : AsinpiSpec32RM m (fn.runM m) := by
  rw [fn_runM]
  exact asinpi_spec m (nearOdd_pieces 24 (by decide +kernel) (run m))

/-- `mathri_asinpif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinpifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.Lane.AsinGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ asinpiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.Lane.AsinGen
