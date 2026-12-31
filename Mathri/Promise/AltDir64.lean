/-
A fast path for the directed roundings of a binary64 `mathri_<func>_cr` (`Mathri.AltDir64`): in a
directed mode and on an `x` whose absolute value's word is in `[lo, bound)`, the C entry runs the
program `alt` in the caller's mode, with no change of mode; `alt` returns NaN when it cannot decide,
and the entry then takes the cold path of `Mathri.Dir64` (the interval version in round-to-nearest).
Where rounding `F` does not say what the family's promise states (the sign of a zero, a pole), `alt` may
also return that value (`special`).
-/
module

public import Mathri.Promise.Alt64
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- The quiet NaN that an undecided `alt` returns. -/
def altNaN64 : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- What a result `y` of `alt` that is not NaN satisfies, `v` the value: `v` rounded in the mode, or the
value `s` that the family's promise states. -/
def AltDirOK (s : Option Binary64) (m : IR.Mode) (v : ℝ) (y : Binary64) : Prop :=
  match s with
  | none => F64.IsRound m v y
  | some z => F64.IsRound m v y ∨ y = z

theorem AltDirOK.of {s : Option Binary64} {m : IR.Mode} {v : ℝ} {y : Binary64}
    (h : F64.IsRound m v y ∨ s = some y) : AltDirOK s m v y := by
  unfold AltDirOK
  cases s with
  | none => exact h.resolve_right (fun e => nomatch e)
  | some z => exact h.imp_right fun e => (Option.some.inj e).symm

/-- A program of the caller's mode for the directed roundings of `F` on `|x|`'s word below
`bound`: NaN, or `F x` rounded in the mode (or `special x`). -/
structure AltDir64 where
  /-- The family of `Mathri.Dir64` whose cold path takes the inputs `alt` leaves. -/
  func : String
  F : Erased (ℝ → ℝ)
  /-- The program of the caller's mode: printed hidden and guard-free, `mathri_<func>_cr_any`. -/
  alt : IR.Fn1D
  /-- The C runs `alt` on `|x|`'s word in `[lo, bound)` only. `lo` keeps out the inputs on which
  `alt` would raise a flag that the cold path does not (an exact result, a tiny intermediate), or
  would be wrong. -/
  lo : BitVec 64
  bound : BitVec 64
  /-- The value the family's promise states where rounding `F` does not say it: a signed zero, a pole. -/
  special : Binary64 → Option Binary64 := fun _ => none
  anyMode : ∀ m : IR.Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x : Binary64,
    F64.Fin64 x → ¬ alt64Cond lo x → alt64Cond bound x →
    alt.runM m x = altNaN64 ∨ AltDirOK (special x) m (F.out (F64.val x)) (alt.runM m x)
  /-- Where a program that is itself right in every mode is what `alt` runs before, `alt` pays only on
  `|x|`'s word below `worth`: the C tries it when that holds of `x`, or of one of the lanes. It says nothing
  of the results. -/
  worth : BitVec 64 := bound
  /-- The theorem of `anyMode`, for the C file. -/
  theorem_ : String
  /-- An optional SPMD program. The input window, fallback and promise are the scalar ones. -/
  spmd : Option { f : IR.Fn1D // ∀ m : IR.Mode,
    (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ x : Binary64,
    F64.Fin64 x → ¬ alt64Cond lo x → alt64Cond bound x →
    f.runM m x = altNaN64 ∨ AltDirOK (special x) m (F.out (F64.val x)) (f.runM m x) } := none

end Mathri
