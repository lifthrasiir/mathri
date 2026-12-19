/-
Binary32 programs of two arguments run, outside round-to-nearest, by a program of the same family
proved in every mode (`Mathri.AltMode32Of2`), as `Mathri.AltMode32` for one argument: the C entry
`MATHRI_RM_ALT(g, x, y)` in place of the rounding-mode guard.
-/
module

public import Mathri.Promise
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- What a program of two arguments does behind `MATHRI_RM_ALT(g)`, as `IR.Fn1.runAlt`. -/
def IR.Fn2.runAlt (f g : IR.Fn2) (m : IR.Mode) (x y : Binary32) : Binary32 :=
  if m = .nearest then f.run x y else g.runM m x y

theorem IR.Fn2.runAlt_nearest (f g : IR.Fn2) : f.runAlt g .nearest = f.run :=
  funext fun _ => funext fun _ => ite_eq_left_iff.2 (fun h => absurd rfl h)

theorem IR.Fn2.runAlt_ne (f g : IR.Fn2) {m : IR.Mode} (h : m ≠ .nearest) :
    f.runAlt g m = g.runM m :=
  funext fun _ => funext fun _ => ite_eq_right_iff.2 (fun h' => absurd h' h)

/-- A binary32 program of two arguments that keeps its promise in every rounding mode by running,
outside round-to-nearest, a program of the same family that does in every mode (`alt`, an entry of
`Mathri.Registry.anyModes32Of2`), as `AltMode32`. -/
structure AltMode32Of2 where
  F : Family IR.Fn2
  onRun : (Binary32 → Binary32 → Binary32) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun f.run a
  impl : Impl F
  alt : AnyMode32Of2
  anyMode : ∀ m : IR.Mode, onRun (impl.fn.runAlt alt.impl.fn m) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

/-- As `AnyMode32.alt_any`, for two arguments. -/
theorem AnyMode32Of2.alt_any (a : AnyMode32Of2) (impl : Impl a.F) (hacc : a.impl.acc = impl.acc)
    (m : IR.Mode) : a.onRun (impl.fn.runAlt a.impl.fn m) impl.acc := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn2.runAlt_nearest]; exact (a.promise_iff _ _).1 impl.sound
  · rw [IR.Fn2.runAlt_ne _ _ h, ← hacc]; exact a.anyMode m

/-- `impl`, run as `a`'s program outside round-to-nearest (`Mathri.AltMode32Of2`). -/
def AnyMode32Of2.alt (a : AnyMode32Of2) (impl : Impl a.F) (hacc : a.impl.acc = impl.acc)
    (thm : String) : AltMode32Of2 :=
  ⟨a.F, a.onRun, a.promise_iff, impl, a, a.alt_any impl hacc, thm⟩

end Mathri
