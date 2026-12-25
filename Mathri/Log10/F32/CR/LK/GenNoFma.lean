/-
`mathri_log10f_cr` without FMA: the kernel `LK` in products and sums (`Mathri.Log.F32.CR.LK.NoFma`) with its
bracket test, and where that fails the program of `Mathri.Log10.F32.CR.Gen`, as a cold function.
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.log10f_cell`.
-/
module

public import Mathri.Log10.F32.CR.LK.Data
public import Mathri.Log10.F32.CR.Gen
public import Mathri.Log.F32.CR.LK.NoFma

@[expose] public section

namespace Mathri.Log10.F32.CR.LK.GenNoFma

open Mathri.Log.LK

/-- `mathri_log10f_cr` without FMA. -/
def fn : Mathri.IR.Fn1 := logFnN Data.W Log10.F32.CR.Gen.fn "log10f_cr_slow_nf" "mathri_log10f_cr"

/-- **`mathri_log10f_cr` without FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log10f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log10Spec32RM m (fn.runM m) := by
  obtain ⟨h1, -⟩ := Log10.F32.CR.Gen.spec m
  rw [show fn.runM m = _ from logFnN_runM m _ _ _ _]
  refine ⟨fun x hx hpos => ?_, logShellN_ends m _ _⟩
  have e : ∀ X : ℝ, Real.logb 10 X = 1 / Real.log 10 * Real.log X := fun X => by
    unfold Real.logb; ring
  have h := h1 x hx hpos
  rw [e] at h ⊢
  exact logShellN_pos m Data.ok hx hpos h

/-- `mathri_log10f_cr` without FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog10fCR where
  fn := fn
  theorem_ := "Mathri.Log10.F32.CR.LK.GenNoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log10Spec32CR_of_RM (spec .nearest)

end Mathri.Log10.F32.CR.LK.GenNoFma
