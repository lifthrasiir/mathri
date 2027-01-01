/-
`mathri_asinf_cr` with FMA in SPMD code (docs/atanf.md, "One path"): one path for every input
(`Mathri.Atan.Lane.asinIR`). Below `2^-12` it is `x·(1 + 2^-25)`. Correctly rounded in every rounding mode under `Mathri.TMD.asinf_cell` (`spec`).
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

namespace Mathri.Atan.F32.CR.Lane.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atan.Lane FloatLib.Floats

/-- `mathri_asinf_cr`. -/
def fn : Fn1 := ⟨"mathri_asinf_cr", laneTinyIR (asinIR coefA)⟩

theorem fn_runM (m : Mode) : fn.runM m = laneTinyF m (asinL m coefA) :=
  funext fun x => laneTinyIR_evalM m (asinIR_evalM m coefA) x

private theorem run (m : Mode) : ∀ i < 2, nearOdd m (asinL m coefA)
    ((Mathri.TMD.asinfCellNear.drop (i * 10)).take 10) = true := by
  cases m with
  | nearest =>
    intro i hi
    interval_cases i
    · exact Run.Nearest.asin0
    · exact Run.Nearest.asin1
  | nearestAway =>
    intro i hi
    interval_cases i
    · exact Run.NearestAway.asin0
    · exact Run.NearestAway.asin1
  | down =>
    intro i hi
    interval_cases i
    · exact Run.Down.asin0
    · exact Run.Down.asin1
  | up =>
    intro i hi
    interval_cases i
    · exact Run.Up.asin0
    · exact Run.Up.asin1
  | towardZero =>
    intro i hi
    interval_cases i
    · exact Run.TowardZero.asin0
    · exact Run.TowardZero.asin1
  | away =>
    intro i hi
    interval_cases i
    · exact Run.Away.asin0
    · exact Run.Away.asin1

/-- **`mathri_asinf_cr` is correctly rounded in every rounding mode**, under `Mathri.TMD.asinf_cell`. -/
theorem spec (m : Mode) : AsinSpec32RM m (fn.runM m) := by
  rw [fn_runM]
  exact asin_spec m (nearOdd_pieces 2 (by decide +kernel) (run m))

/-- `mathri_asinf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.Lane.AsinGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ asinSpec32CR_of_RM (spec .nearest)

end Mathri.Atan.F32.CR.Lane.AsinGen
