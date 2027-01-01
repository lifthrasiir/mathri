/-
`mathri_atan2f_p0_rows`: `atan2f` by the rows of `Mathri.Atan2.Row.cellFn` in the caller's rounding mode, with
`mathri_atan2f_p0_any` as its slow path. Correctly rounded where it is fast, and
faithful in every rounding mode on all arguments (`any`), with no axiom: what the `_pN` with FMA run outside round-to-nearest
(`Mathri.Registry.altModes32Of2`).
-/
module

public import Mathri.Atan2.Row.Cell32
public import Mathri.Atan2.F32.CR.Row.Rows
public import Mathri.Atan2.F32.P0.Gen
import Mathri.Atan2.F32.CR.Row.Spec
import Mathri.Atan2.F32.Spec
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Atan2.F32.P0.RowAny

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row FloatLib.Floats
open Mathri.Real (atan2R)

theorem abs_atan2R_le {y x : Binary32} (hy : F32.Fin32 y) (y0 : F32.val y ≠ 0) (x0 : F32.val x ≠ 0) :
    |atan2R (F32.val y) (F32.val x)| ≤ 4 := by
  obtain ⟨m0, m4⟩ := a2fF_bnd (F32.val y) (F32.val x)
  rw [atan2R_sgn hy y0 x0, abs_mul, abs_of_nonneg m0]
  split_ifs <;> simpa using m4

def fn : Fn2 := cellFn CR.Row.Data.K false Gen.certified.fn "atan2f_p0_rows_slow" "mathri_atan2f_p0_rows"

/-- **Faithful in every rounding mode.** -/
theorem any (m : Mode) : Atan2Spec32 (fn.runM m) 0 := by
  have h := cellFn_cases m CR.Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Gen.certified.fn "atan2f_p0_rows_slow" "mathri_atan2f_p0_rows"
  obtain ⟨s1, s2⟩ := Gen.any m
  refine ⟨fun y x hy hx y0 x0 => ?_, ends_of_slow (fun y x => (h y x).imp id
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
  rcases h y x with h | ⟨-, -, -, -, h1, -⟩
  · rw [fn, h]; exact s1 y x hy hx y0 x0
  · rw [one_mul] at h1
    rw [zpow_zero, one_mul]
    exact h1.err_ulp (abs_atan2R_le hy y0 x0)

def certified : CertifiedAtan2f where
  fn := fn
  p := 0
  theorem_ := "Mathri.Atan2.F32.P0.RowAny.certified"
  sound := by
    have h := any .nearest
    rwa [show fn.runM .nearest = fn.run from funext fun y => funext fun x => fn.runM_nearest y x] at h

end Mathri.Atan2.F32.P0.RowAny
