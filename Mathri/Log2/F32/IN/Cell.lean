/-
The direct check of one input of the binary32 `log2` for its strict axiom, for the inputs near an
excepted lane of `Mathri.Log2.F32.IN.Cert` that are not powers of two: `log2 x` lies strictly
between two neighbouring binary32 numbers, with room `b(x)` on both sides, by enclosures of `2^y` at
both (`Mathri.Log.F32.IN.ptOK`).
-/
module

public import Mathri.Log.F32.IN.Cell

@[expose] public section

namespace Mathri.Log2.F32.IN

open Mathri.F32 Mathri.Log.F32.CR Mathri.Log.F32.IN

/-- Lane `J` of a region of `±q0` in the binade `2^(k-24)` is an integer `y = (±q0 + 2J)·2^(k-48)`,
at least `-149`: the only binary32 within its margin is `2^y`. -/
def intLane (neg : Bool) (k q0 J : ℕ) : Bool :=
  (((if neg then -(q0 : ℤ) else q0) + 2 * J) * 2 ^ k) % 2 ^ 48 == 0 &&
    decide (-149 * 2 ^ 48 ≤ ((if neg then -(q0 : ℤ) else q0) + 2 * J) * 2 ^ k)

/-- An input `(w, neg, Ng, kk, c)`: `|log2 x| ± b(x)` lie strictly between the binary32 numbers
`Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`, `b(x) ≤ c·2^-53·|log2 x|`. -/
def ptCellOK (c : ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  wordOK c.1 && Nat.ble c.2.2.2.1 31 &&
    (c.2.2.2.2 == 8 || c.2.2.2.2 == 2 && Nat.ble 20 c.2.2.2.1) &&
    ptOK true c.2.1 c.2.2.1 c.2.2.2.1 (wordQ c.1).1 (wordQ c.1).2 (c.2.2.2.2 * (c.2.2.1 + 1))
      (2 ^ (100 - c.2.2.2.1))

end Mathri.Log2.F32.IN
