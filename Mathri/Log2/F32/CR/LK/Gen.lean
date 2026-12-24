/-
`mathri_log2f_cr` with FMA (docs/log2f.md): the kernel `LK` (`Mathri.Log.F32.CR.LK.Fn`) with its
bracket test, and where that fails the program of `Mathri.Log2.F32.CR.CellPoly.GenFma`, as a cold function.
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.log2f_cell`.
-/
module

public import Mathri.Log2.F32.CR.LK.Data
public import Mathri.Log2.F32.CR.CellPoly.GenFma
import Mathri.Log.F32.CR.LK.Spec

@[expose] public section

namespace Mathri.Log2.F32.CR.LK.Gen

open Mathri.Log.LK

/-- `mathri_log2f_cr` with FMA. -/
def fn : Mathri.IR.Fn1 := logFn Data.W CellPoly.GenFma.fn "log2f_cr_slow" "mathri_log2f_cr"

/-- **`mathri_log2f_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log2f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log2Spec32RM m (fn.runM m) := by
  obtain ⟨h1, h2⟩ := CellPoly.GenFma.spec m
  rw [show fn.runM m = _ from logFn_runM m _ _ _ _]
  refine ⟨fun x hx hpos => ?_, logShell_ends m _ h2⟩
  have e : ∀ X : ℝ, Real.logb 2 X = 1 / Real.log 2 * Real.log X := fun X => by
    unfold Real.logb; ring
  have h := h1 x hx hpos
  rw [e] at h ⊢
  exact logShell_pos m Data.ok hx hpos h

/-- `mathri_log2f_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog2fCR where
  fn := fn
  theorem_ := "Mathri.Log2.F32.CR.LK.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log2Spec32CR_of_RM (spec .nearest)

end Mathri.Log2.F32.CR.LK.Gen
