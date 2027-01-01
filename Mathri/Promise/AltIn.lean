/-
Interval versions of another program outside round-to-nearest (`Mathri.AltIn`): the C runs `fn` in the directed
modes, with no change of mode (`Mathri.Registry.Entries.altIns`), and the family's own program in
round-to-nearest. `fn` keeps the family's promise when every operation rounds in a directed mode. It need not in
round-to-nearest, where it never runs: a pair of faithful results, of `sincos`, ends with `Mathri.F64.fixDD`,
which is faithful in the directed modes only.
-/
module

public import Mathri.Promise.AnyModeIn

@[expose] public section

namespace Mathri

/-- A program `fn` that keeps the promise of the family `F` in the three directed modes. -/
structure AltIn where
  {Fn : Type}
  F : InFamily Fn
  /-- The promise, of the function a program computes. -/
  onRun : F.progs.RunTy → Prop
  promise_iff : ∀ f, F.promise f ↔ onRun (F.progs.runM .nearest f)
  fn : Fn
  directed : ∀ m : IR.Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → onRun (F.progs.runM m fn)
  /-- The theorem of `directed`, for the C file. -/
  theorem_ : String

/-- A program right in every mode is right in the directed ones. -/
def AnyModeIn.toAlt (a : AnyModeIn) : AltIn :=
  ⟨a.F, a.onRun, a.promise_iff, a.fn, fun m _ => a.anyMode m, a.theorem_⟩

end Mathri
