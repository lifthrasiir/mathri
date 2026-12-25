/-
The real part of the binary64 complex logarithms, `log(u² + y²)/(2L)` for `u` the real part of `z`
or of `1 + z` (`reF64`; within 8 ulp off the pole, `Mathri.Complex.Log.F64.ReErr`). With
`W = u² + y²` as computed:

- for `1/2 < W ≤ 2` it is `log1p(T)/(2L)`, `T = u² + y² - 1` from `nearF`: with `|u| = 1 + d`,
  `d` exact, or for `log z` the larger of `|x|`, `|y|`;
- elsewhere it is `log(W)/(2L)`, whose argument's `4·2^-53` counts at most by `1/log 2`;
- with a part above `2^500`, or both below `2^-500`, both are first scaled by `2^∓600`, and
  `± 600 log 2/L` is added.
-/
module

public import Mathri.Complex.Log.F64.Near
public import Mathri.Complex.Log.F64.Arg
public import Mathri.Complex.Log.F32.Re

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 OnGrid fmt)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The words of `2^500`, `2^-500`, `2^600`, `2^-600`, `2` and `-2`. -/
def wBig : ℕ := 0x5f30000000000000
def wTiny : ℕ := 0x20b0000000000000
def wUp : ℕ := 0x6570000000000000
def wDown : ℕ := 0x1a70000000000000
def wTwo : ℕ := 0x4000000000000000
def wMTwo : ℕ := 0xc000000000000000

/-- The word of `2^100`. -/
def wLarge : ℕ := 0x4630000000000000

/-- `u`: `x`, or `1 + x` rounded once (`x` itself above `2^100`). -/
def uF64 (one : Bool) (X : Binary64) : Binary64 :=
  if one then (if decide (d64 wLarge < absF X) = true then X else d64 wOne + X) else X

/-- `d` and `b` with `(1 + d)² + b² = u² + y²`, for a `u² + y²` near 1; `U = |u|`, `V = |y|`. -/
def dF (one : Bool) (X U V : Binary64) : Binary64 :=
  if one then (if decide (X < d64 wMOne) = true then d64 wMTwo - X else X)
  else (if decide (U < V) = true then V else U) - d64 wOne

def bF (one : Bool) (Y U V : Binary64) : Binary64 :=
  if one then Y else (if decide (U < V) = true then U else V)

/-- The middle range. -/
def midF (one : Bool) (lg lp : Binary64 → Binary64) (X Y U : Binary64) : Binary64 :=
  let W := nF U Y
  let A := absF U
  let B := absF Y
  let far := d64 wHalf * lg W
  if decide (d64 wHalf < W) = true then
    (if decide (d64 wTwo < W) = true then far else d64 wHalf * lp (nearF (dF one X A B) (bF one Y A B)))
  else far

/-- The larger of `|u|` and `|y|`. -/
def maxF (U Y : Binary64) : Binary64 :=
  if decide (absF U < absF Y) = true then absF Y else absF U

/-- The real part. -/
def reF64 (one : Bool) (lg lp : Binary64 → Binary64) (kw : ℕ) (X Y : Binary64) : Binary64 :=
  let U := uF64 one X
  if decide (d64 wBig < maxF U Y) = true then
    d64 wHalf * lg (nF (U * d64 wDown) (Y * d64 wDown)) + d64 kw
  else if decide (maxF U Y < d64 wTiny) = true then
    d64 wHalf * lg (nF (U * d64 wUp) (Y * d64 wUp)) + -d64 kw
  else midF one lg lp X Y U

/-! ## Constants -/

theorem eta_pos : 0 < halfSub := halfSub_facts.1

theorem wspec (w : ℕ) (q : ℚ) (h : F64.decodes w q = true) :
    Fin64 (d64 w) ∧ val (d64 w) = q := F64.of_decodes h

theorem wBig_spec : Fin64 (d64 wBig) ∧ val (d64 wBig) = 2 ^ 500 := by
  have := wspec wBig (2 ^ 500) (by decide +kernel); push_cast at this; exact this
theorem wTiny_spec : Fin64 (d64 wTiny) ∧ val (d64 wTiny) = 1 / 2 ^ 500 := by
  have := wspec wTiny (1 / 2 ^ 500) (by decide +kernel); push_cast at this; exact this
theorem wUp_spec : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ 600 := by
  have := wspec wUp (2 ^ 600) (by decide +kernel); push_cast at this; exact this
theorem wDown_spec : Fin64 (d64 wDown) ∧ val (d64 wDown) = 1 / 2 ^ 600 := by
  have := wspec wDown (1 / 2 ^ 600) (by decide +kernel); push_cast at this; exact this
theorem wTwo_spec : Fin64 (d64 wTwo) ∧ val (d64 wTwo) = 2 := by
  have := wspec wTwo 2 (by decide +kernel); push_cast at this; exact this
theorem wMTwo_spec : Fin64 (d64 wMTwo) ∧ val (d64 wMTwo) = -2 := by
  have := wspec wMTwo (-2) (by decide +kernel); push_cast at this; exact this

end Mathri.Complex.Log
