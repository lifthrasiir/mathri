/-
Binary64 programs run, outside round-to-nearest, by a program proved in the caller's mode
(`Mathri.AltMode64`): the C entry `MATHRI_RM_ALT64(f, g, b, x)` runs, in a directed mode and on
an `x` whose absolute value's word is below `b`, the program `g` with no change of mode; on every
other `x` the program `f` in round-to-nearest (`f__rn`, behind the rounding-mode guard). `g` is a
guard-free fast path: it need not handle the ends (NaN, infinities, overflow, underflow), which
stay with `f`.
-/
module

public import Mathri.Promise
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- Whether `MATHRI_RM_ALT64` runs the program of the caller's mode on `x`: the word of `|x|`
below `b`. -/
def alt64Cond (b : BitVec 64) (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < b.toNat

instance (b : BitVec 64) (x : Binary64) : Decidable (alt64Cond b x) := by
  unfold alt64Cond; infer_instance

/-- What a binary64 program `f` does behind `MATHRI_RM_ALT64(f, g, b, x)` in the mode `m`. -/
def IR.Fn1D.runAlt64 (f g : IR.Fn1D) (b : BitVec 64) (m : IR.Mode) (x : Binary64) : Binary64 :=
  if m ≠ .nearest ∧ alt64Cond b x then g.runM m x else f.run x

/-- The rounding modes of C (Annex F): round-to-nearest-away and round-away have none. -/
def IR.Mode.InC (m : IR.Mode) : Prop := m = .nearest ∨ m = .down ∨ m = .up ∨ m = .towardZero

/-- A binary64 program of one argument that keeps its promise in every rounding mode of C by
running, outside round-to-nearest and on `|x|`'s word below `bound`, the program `alt` in the
caller's mode, and elsewhere itself in round-to-nearest. -/
structure AltMode64 where
  F : Family IR.Fn1D
  onRun : (Binary64 → Binary64) → Acc → Prop
  promise_iff : ∀ f a, F.promise f a ↔ onRun f.run a
  impl : Impl F
  /-- The program of the caller's mode: printed hidden and guard-free, `MATHRI_IMPL_ALT`. -/
  alt : IR.Fn1D
  bound : BitVec 64
  anyMode : ∀ m : IR.Mode, m.InC → onRun (impl.fn.runAlt64 alt bound m) impl.acc
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

end Mathri
