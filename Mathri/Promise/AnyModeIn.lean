/-
Interval versions proved in every rounding mode (`Mathri.AnyModeIn`): the C runs them without the
rounding-mode guard (`Mathri.Registry.anyModesIn`), as it runs the programs of
`Mathri.Registry.anyModes32`.

An interval version's promise does not depend on the mode: its ends are the roundings of the
exact result down and up (`Mathri.F32.EnclX`, `Mathri.F64.EnclX`), so a program that keeps the
promise when every operation rounds in `m` (`InKind.runM`) returns in `m` what it returns in
round-to-nearest. The family's promise is a property of the function the program computes
(`onRun`, `promise_iff`), which holds of the program run in each mode.
-/
module

public import Mathri.Promise
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri

open FloatLib.Floats

namespace InKind

/-- The function an interval program computes. -/
def RunTy : {Fn : Type} → InKind Fn → Type
  | _, .f32 => Binary32 → Binary32 × Binary32
  | _, .f32x2 => Binary32 → Binary32 → Binary32 × Binary32
  | _, .f64x2 => Binary64 → Binary64 → Binary64 × Binary64
  | _, .f64 => Binary64 → Binary64 × Binary64
  | _, .f32n => Binary32 → BitVec 64 → Binary32 × Binary32
  | _, .f64n => Binary64 → BitVec 64 → Binary64 × Binary64

/-- The function an interval program computes when every operation rounds in `m`. -/
def runM : {Fn : Type} → (k : InKind Fn) → IR.Mode → Fn → k.RunTy
  | _, .f32, m, f => f.runM m
  | _, .f32x2, m, f => f.runM m
  | _, .f64x2, m, f => f.runM m
  | _, .f64, m, f => f.runM m
  | _, .f32n, m, f => f.runM m
  | _, .f64n, m, f => f.runM m

end InKind

/-- An interval program `fn` of the family `F` that keeps the family's promise in every rounding
mode. `implThm` names the theorem of the program as the registry lists it (`InImpl.theorem_`, or
`InNf.theorem_` for an FMA-free variant), so that `mathri-emit` drops the guard of that program
only. -/
structure AnyModeIn where
  {Fn : Type}
  F : InFamily Fn
  onRun : F.progs.RunTy → Prop
  promise_iff : ∀ f, F.promise f ↔ onRun (F.progs.runM .nearest f)
  fn : Fn
  implThm : String
  anyMode : ∀ m : IR.Mode, onRun (F.progs.runM m fn)
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- The program keeps the family's promise (in round-to-nearest). -/
theorem AnyModeIn.sound (a : AnyModeIn) : a.F.promise a.fn :=
  (a.promise_iff a.fn).2 (a.anyMode .nearest)

end Mathri
