/-
Unary binary64 programs that need no rounding-mode guard.
-/
module

public import Mathri.Promise
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- As `AnyMode32` for a binary64 program whose own body works in every mode. -/
structure AnyMode64 where
  F : Family IR.Fn1D
  onRun : (Binary64 → Binary64) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun f.run a
  impl : Impl F
  anyMode : ∀ m : IR.Mode, onRun (impl.fn.runM m) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

end Mathri
