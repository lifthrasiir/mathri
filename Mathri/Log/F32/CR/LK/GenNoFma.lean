/-
`mathri_logf_cr` without FMA: the kernel `LK` in products and sums (`Mathri.Log.F32.CR.LK.NoFma`) with its
bracket test, and where that fails the program of `Mathri.Log.F32.CR.CellPoly.Gen`, as a cold function.
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.logf_cell`.
-/
module

public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Log.F32.CR.CellPoly.Gen
public import Mathri.Log.F32.CR.LK.NoFma

@[expose] public section

namespace Mathri.Log.F32.CR.LK.GenNoFma

open Mathri.Log.LK

/-- `mathri_logf_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := logFnN Data.W Log.F32.CR.CellPoly.Gen.fn "logf_cr_slow_nf" "mathri_logf_cr"

/-- **`mathri_logf_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.logf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : LogSpec32RM m (fn.runM m) := by
  obtain ⟨h1, -⟩ := Log.F32.CR.CellPoly.Gen.spec m
  rw [show fn.runM m = _ from logFnN_runM m _ _ _ _]
  refine ⟨fun x hx hpos => ?_, logShellN_ends m _ _⟩
  have e : ∀ X : ℝ, Real.log X = 1 * Real.log X := fun X => by
    rw [one_mul]
  have h := h1 x hx hpos
  rw [e] at h ⊢
  exact logShellN_pos m Data.ok hx hpos h

/-- `mathri_logf_cr` without FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLogfCR where
  fn := fn
  theorem_ := "Mathri.Log.F32.CR.LK.GenNoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ logSpec32CR_of_RM (spec .nearest)

end Mathri.Log.F32.CR.LK.GenNoFma
