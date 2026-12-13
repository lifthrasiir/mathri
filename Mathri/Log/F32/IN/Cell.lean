/-
The direct checks of one input for the strict axioms of the binary32 `log` and `log2`
(`Mathri.TMD.logf_in_tmd`, `Mathri.TMD.log2f_in_tmd`), for the inputs near an excepted lane of
their certificates: `log x` (or `log2 x`) lies strictly between two neighbouring binary32 numbers,
with room on both sides, by enclosures of `e^y` (or `2^y`) at both (`Mathri.F32.expLt`, `expGt`, as
in `Mathri.Log.F32.CR.cellOK`).

* `boundsOK`, `ptOK`: the checks, between any two bounds and between two neighbours.
* `ptCellOK`: an input of `log` that is not a hard case, with room `b(x)` (`Mathri.TMD.logfB`).
* `hardPtOK`: a hard case of `Mathri.TMD.logfInHard`, between its two listed ends.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Log.F32.IN.TMD

@[expose] public section

namespace Mathri.Log.F32.IN

open Mathri.F32 Mathri.Log.F32.CR

/-- `log(xn/xd) ± t` (`log2` when `two`), `0 ≤ t ≤ bn/bd`, lie strictly between `±lo` and `±hi`
(units of `2^-48`). -/
def boundsOK (two neg : Bool) (lo hi xn xd bn bd : ℕ) : Bool :=
  Nat.ble (2 * bn) bd && Nat.blt 0 xd &&
    (if two then exp2Lt else expLt) neg (if neg then hi else lo) (xn * (bd * bd))
      (xd * (bd * bd + bn * bd + bn * bn)) &&
    (if two then exp2Gt else expGt) neg (if neg then lo else hi) (xn * bd) (xd * (bd - bn))

/-- `|log(xn/xd)| ± t` (`log2` when `two`), `0 ≤ t ≤ bn/bd`, lie strictly between the neighbouring
binary32 numbers `Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`. -/
def ptOK (two neg : Bool) (Ng kk xn xd bn bd : ℕ) : Bool :=
  Nat.ble (2 ^ 23) Ng && Nat.blt Ng (2 ^ 24) &&
    boundsOK two neg (2 * Ng * 2 ^ kk) ((2 * Ng + 2) * 2 ^ kk) xn xd bn bd

/-- An input `(w, neg, Ng, kk, c)` of `log`: `|log x| ± b(x)` lie strictly between
`Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`, `b(x) ≤ c·2^-53·|log x|`. -/
def ptCellOK (c : ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  wordOK c.1 && Nat.ble c.2.2.2.1 30 &&
    (c.2.2.2.2 == 9 || c.2.2.2.2 == 4 && Nat.ble 20 c.2.2.2.1) &&
    ptOK false c.2.1 c.2.2.1 c.2.2.2.1 (wordQ c.1).1 (wordQ c.1).2 (c.2.2.2.2 * (c.2.2.1 + 1))
      (2 ^ (100 - c.2.2.2.1))

/-- A hard case `(w, neg, Ng, kk)` of `log`: `log x` lies strictly between `±Ng·2^(kk-47)` and
`±(Ng+1)·2^(kk-47)`, which are the listed ends. -/
def hardPtOK (c : ℕ × Bool × ℕ × ℕ) : Bool :=
  wordOK c.1 && ptOK false c.2.1 c.2.2.1 c.2.2.2 (wordQ c.1).1 (wordQ c.1).2 0 1 &&
    Mathri.TMD.logfInHard.lookup c.1 == some (if c.2.1 then
      (cellWord true (c.2.2.1 + 1) c.2.2.2, cellWord true c.2.2.1 c.2.2.2) else
      (cellWord false c.2.2.1 c.2.2.2, cellWord false (c.2.2.1 + 1) c.2.2.2)) &&
    Mathri.F32.decodes (cellWord c.2.1 c.2.2.1 c.2.2.2) (cellQ c.2.1 c.2.2.1 c.2.2.2) &&
    Mathri.F32.decodes (cellWord c.2.1 (c.2.2.1 + 1) c.2.2.2) (cellQ c.2.1 (c.2.2.1 + 1) c.2.2.2)

end Mathri.Log.F32.IN
