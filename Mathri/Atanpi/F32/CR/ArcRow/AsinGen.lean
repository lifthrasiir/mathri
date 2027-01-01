/-
`mathri_asinpif_cr` (docs/asinpif.md, "Rows"): in every rounding mode one polynomial for each cell of
`2^-6 ≤ |x| < 1` and one square root (`Mathri.Atan.ArcRow.ir`), a short one below
(`Mathri.Atanpi.asinpiSmallIR`), and for the other inputs that of `Mathri.Atanpi.F32.CR.AsinGen`, called as a
cold function. Correctly rounded in every rounding mode under `Mathri.TMD.asinpif_cell` (`spec`).
-/
module

public import Mathri.Atanpi.F32.CR.ArcRow.Rows
public import Mathri.Atanpi.F32.CR.ArcRow.SmallSpec
public import Mathri.Atanpi.F32.CR.AsinGen
import Mathri.Atanpi.F32.CR.ArcRow.SmallRun.Nearest
import Mathri.Atanpi.F32.CR.ArcRow.SmallRun.NearestAway
import Mathri.Atanpi.F32.CR.ArcRow.SmallRun.Down
import Mathri.Atanpi.F32.CR.ArcRow.SmallRun.Up
import Mathri.Atanpi.F32.CR.ArcRow.SmallRun.TowardZero
import Mathri.Atanpi.F32.CR.ArcRow.SmallRun.Away

@[expose] public section

namespace Mathri.Atanpi.F32.CR.ArcRow.AsinGen

open Mathri.IR Mathri.Atanpi Mathri.Atan.ArcRow FloatLib.Floats

/-- `mathri_asinpif_cr`. -/
def fn : Fn1 :=
  ⟨"mathri_asinpif_cr", ir Data.T none (smallRestIR asinpiSmallIR (CR.AsinGen.fn.cold "asinpif_cr_slow" (v# 1)))⟩

theorem fn_runM (m : Mode) (x : Binary32) :
    fn.runM m x = model m Data.T none (smallRest m (asinpiSmall m) (CR.AsinGen.fn.runM m)) x :=
  (ir_evalM m (by decide +kernel) _ _ x).trans (congrArg (fun f => model m Data.T none f x)
    (funext fun x => smallRestIR_evalM m (asinpiSmallIR_evalM m) _ x))

private theorem near_small (m : Mode) : nearOddS m (asinpiSmall m) 0 Mathri.TMD.asinpifCellNear = true := by
  cases m with
  | nearest => exact SmallRun.Nearest.run
  | nearestAway => exact SmallRun.NearestAway.run
  | down => exact SmallRun.Down.run
  | up => exact SmallRun.Up.run
  | towardZero => exact SmallRun.TowardZero.run
  | away => exact SmallRun.Away.run

private theorem fast (m : Mode) {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.IsRound m (asinpiR (F32.val x)) (model m Data.T none (smallRest m (asinpiSmall m) (CR.AsinGen.fn.runM m)) x) := by
  have F := fast_range h
  unfold asinpiR
  have := asin_isRound φ_ok (by positivity) (by decide) rows (smallRest m (asinpiSmall m) (CR.AsinGen.fn.runM m)) F.1 h.1 h.2 m (near_asin m) ?_
  · rwa [one_div_mul_eq_div] at this
  · obtain ⟨f, v, b⟩ := abs32_word h.1 h.2
    obtain ⟨-, -, -, -, -, A, A1⟩ := arg_spec h.1 h.2
    have := Mathri.TMD.asinpif_cell _ f (by rw [v]; exact lt_of_lt_of_le (by norm_num) A) (by rw [v]; exact lt_of_le_of_lt A1 (by norm_num))
    rw [b] at this
    unfold Mathri.TMD.asinpifCellB at this
    rw [v] at this
    unfold AxCell
    simp only [one_div_mul_eq_div] at this ⊢
    exact this

/-- **`mathri_asinpif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinpif_cell`. -/
theorem spec (m : Mode) : AsinpiSpec32RM m (fn.runM m) := by
  have hs := asinpiRest_spec m (CR.AsinGen.spec m) (near_small m)
  rw [show fn.runM m = model m Data.T none (smallRest m (asinpiSmall m) (CR.AsinGen.fn.runM m)) from funext (fn_runM m)]
  refine ⟨fun x hx h1 h0 => ?_, ⟨fun x hx => by
    rw [model_rest _ _ _ _ (fun h => hx (by obtain ⟨a, -, -, b⟩ := fast_range h; exact ⟨a, b.le⟩))]; exact hs.2.1 x hx, fun x hx h0 => by
    rw [model_rest _ _ _ _ (fun h => (fast_range h).2.1 h0)]; exact hs.2.2.1 x hx h0,
    by rw [model_rest _ _ _ _ (by decide)]; exact hs.2.2.2.1,
    by rw [model_rest _ _ _ _ (by decide)]; exact hs.2.2.2.2⟩⟩
  by_cases h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
  · exact fast m h
  · rw [model_rest _ _ _ _ h]; exact hs.1 x hx h1 h0

/-- `mathri_asinpif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinpifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.ArcRow.AsinGen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸
    asinpiSpec32CR_of_RM (spec .nearest)

end Mathri.Atanpi.F32.CR.ArcRow.AsinGen
