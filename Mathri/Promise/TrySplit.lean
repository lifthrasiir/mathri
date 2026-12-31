/-
A program of the caller's mode may have a different SPMD fast path. Both must satisfy
the same promise with the same main program, including where the fast path declines.
-/
module

public import Mathri.Promise.Try

@[expose] public section

namespace Mathri

/-- A `TryMode` with a separately verified SPMD fast path. -/
structure TrySplit where
  scalar : TryMode
  spmd : scalar.Fn
  anyMode : ∀ m : IR.Mode, m.InC →
    scalar.onRun (scalar.F.progs.runTry scalar.impl.fn spmd m)
      (scalar.F.progs.failsD scalar.impl.fn) scalar.impl.acc

end Mathri
