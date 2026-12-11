/-
The direct check of one input of the binary32 `log2` for its punctured axiom, for the inputs near an
excepted lane of `Mathri.Log2.F32.IN.Cert` that are not powers of two: `log2 x` lies strictly
between two neighbouring binary32 numbers, with room `b(x)` on both sides, by enclosures of `2^y` at
both (`Mathri.F32.exp2Lt`, `exp2Gt`, as in `Mathri.Log.F32.CR.cellOK`).
-/
import Mathri.Log.F32.CR.Cell

namespace Mathri.Log2.F32.IN

open Mathri.F32 Mathri.Log.F32.CR

/-- Lane `J` of a region of `±q0` in the binade `2^(k-24)` is an integer `y = (±q0 + 2J)·2^(k-48)`,
at least `-149`: the only binary32 within its margin is `2^y`. -/
def intLane (neg : Bool) (k q0 J : ℕ) : Bool :=
  (((if neg then -(q0 : ℤ) else q0) + 2 * J) * 2 ^ k) % 2 ^ 48 == 0 &&
    decide (-149 * 2 ^ 48 ≤ ((if neg then -(q0 : ℤ) else q0) + 2 * J) * 2 ^ k)

/-- `log2(xn/xd) ± t`, `0 ≤ t ≤ bn/bd`, lie strictly between `±lo` and `±hi` (units of `2^-48`). -/
def boundsOK (neg : Bool) (lo hi xn xd bn bd : ℕ) : Bool :=
  Nat.ble (2 * bn) bd && Nat.blt 0 xd &&
    exp2Lt neg (if neg then hi else lo) (xn * (bd * bd)) (xd * (bd * bd + bn * bd + bn * bn)) &&
    exp2Gt neg (if neg then lo else hi) (xn * bd) (xd * (bd - bn))

/-- An input `(w, neg, Ng, kk, c)`: `|log2 x| ± b(x)` lie strictly between the binary32 numbers
`Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`, `b(x) ≤ c·2^-53·|log2 x|`. -/
def ptCellOK (c : ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  wordOK c.1 && Nat.ble c.2.2.2.1 31 && Nat.ble 1 c.2.2.2.1 &&
    Nat.ble (2 ^ 23) c.2.2.1 && Nat.blt c.2.2.1 (2 ^ 24) &&
    (c.2.2.2.2 == 8 || c.2.2.2.2 == 2 && Nat.ble 20 c.2.2.2.1) &&
    boundsOK c.2.1 (2 * c.2.2.1 * 2 ^ c.2.2.2.1) ((2 * c.2.2.1 + 2) * 2 ^ c.2.2.2.1)
      (wordQ c.1).1 (wordQ c.1).2 (c.2.2.2.2 * (c.2.2.1 + 1)) (2 ^ (100 - c.2.2.2.1))

end Mathri.Log2.F32.IN
