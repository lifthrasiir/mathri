/-
A fast path for the directed roundings of a binary64 `mathri_<func>_cr` (`Mathri.AltDir64`): in a
directed mode and on an `x` whose absolute value's word is in `[lo, bound)`, the C entry runs the
program `alt` in the caller's mode, with no change of mode; `alt` returns NaN when it cannot decide,
and the entry then takes the cold path of `Mathri.Dir64` (the interval version in round-to-nearest).
-/
module

public import Mathri.Promise.Alt64
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- The quiet NaN that an undecided `alt` returns. -/
def altNaN64 : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- A program of the caller's mode for the directed roundings of `F` on `|x|`'s word below
`bound`: NaN, or `F x` rounded in the mode. -/
structure AltDir64 where
  /-- The family of `Mathri.Dir64` whose cold path takes the inputs `alt` leaves. -/
  func : String
  F : Erased (ℝ → ℝ)
  /-- The program of the caller's mode: printed hidden and guard-free, `mathri_<func>_cr_any`. -/
  alt : IR.Fn1D
  /-- The C runs `alt` on `|x|`'s word in `[lo, bound)` only. `lo` keeps out the inputs on which
  `alt` would raise a flag that the cold path does not (an exact result, a tiny intermediate); the
  proof needs only `bound`. -/
  lo : BitVec 64
  bound : BitVec 64
  anyMode : ∀ m : IR.Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x : Binary64,
    F64.Fin64 x → alt64Cond bound x → alt.runM m x = altNaN64 ∨ F64.IsRound m (F.out (F64.val x)) (alt.runM m x)
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String

end Mathri
