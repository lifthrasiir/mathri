/-
A binary64 program that runs, outside round-to-nearest, a program of the caller's mode (`Mathri.AltMode64`), with
another form of the latter for its SPMD versions: one that computes the same function in every mode, in a shape that suits
lanes that disagree. `Mathri.TrySplit` is that of `Mathri.TryMode`.
-/
module

public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri

/-- An `AltMode64` and the SPMD form of its program of the caller's mode. -/
structure AltSplit where
  scalar : AltMode64
  spmd : IR.Fn1D
  same : ∀ (m : IR.Mode) (x : FloatLib.Floats.Binary64), spmd.runM m x = scalar.alt.runM m x

/-- **The promise holds of the SPMD form too**, in every mode of C. -/
theorem AltSplit.anyMode (a : AltSplit) (m : IR.Mode) (hm : m.InC) :
    a.scalar.onRun (a.scalar.impl.fn.runAlt64 a.spmd a.scalar.bound m) a.scalar.impl.acc := by
  have e : a.scalar.impl.fn.runAlt64 a.spmd a.scalar.bound m = a.scalar.impl.fn.runAlt64 a.scalar.alt a.scalar.bound m := by
    funext x
    unfold IR.Fn1D.runAlt64
    rw [a.same]
  rw [e]
  exact a.scalar.anyMode m hm

end Mathri
