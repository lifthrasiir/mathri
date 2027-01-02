/-
Programs of two correctly rounded results (`Mathri.InFamily.sincos`) proved in every rounding mode
(`Mathri.CRModeIn`): what the program promises of a run in the mode `m` is the rounding in `m`, so unlike for an
interval version (`Mathri.AnyModeIn`) the promise depends on the mode. The C runs them without the rounding-mode
guard (`Mathri.Registry.crModesIn`): a guard that changes to round-to-nearest would give the wrong results.
-/
module

public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri

/-- A program `fn` of the family `F` that keeps in every rounding mode `m` the promise `onRun m`, which in
round-to-nearest is the family's. `implThm` as in `Mathri.AnyModeIn`. -/
structure CRModeIn where
  {Fn : Type}
  F : InFamily Fn
  onRun : IR.Mode → F.progs.RunTy → Prop
  promise_iff : ∀ f, F.promise f ↔ onRun .nearest (F.progs.runM .nearest f)
  fn : Fn
  implThm : String
  anyMode : ∀ m : IR.Mode, onRun m (F.progs.runM m fn)
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- The program keeps the family's promise (in round-to-nearest). -/
theorem CRModeIn.sound (a : CRModeIn) : a.F.promise a.fn :=
  (a.promise_iff a.fn).2 (a.anyMode .nearest)

end Mathri
