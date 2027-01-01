/-
A `Mathri.TryDir` whose SPMD versions first run another program than the scalar one, with the same promise: what
`Mathri.TrySplit` is to `Mathri.TryMode`.
-/
module

public import Mathri.Promise.Try

@[expose] public section

namespace Mathri

/-- A `TryDir` with a separately verified SPMD fast path. -/
structure TryDirSplit where
  scalar : TryDir
  spmd : scalar.Fn
  anyMode : ∀ m : IR.Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ d : scalar.k.Dom,
    scalar.k.isNaN (scalar.k.runMD spmd m d) = true ∨
      (scalar.k.FinD d ∧ scalar.dom (scalar.k.arg d) ∧
        scalar.k.IsRoundD m (scalar.F.out (scalar.k.arg d)) (scalar.k.runMD spmd m d))

end Mathri
