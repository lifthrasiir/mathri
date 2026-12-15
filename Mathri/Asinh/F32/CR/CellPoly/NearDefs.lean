/-
The inputs of the axioms `Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell` checked one by
one (`Mathri.Asinh.F32.CR.CellPoly.NearCert`): the listed inputs, and the other inputs near an
excepted lane of `Mathri.Asinh.F32.CR.CellPoly.Cert`. A check encloses `e^(±g)` (`e^(2g)` for `tanh`)
at the two ends `g = lo·2^-48`, `hi·2^-48` of a cell of the 25-bit grid (`Mathri.F32.expOK`), and
puts `x` strictly between `G(lo·2^-48 + t)` and `G(hi·2^-48 - t)`, `G = sinh`, `cosh` or `tanh`,
for every `0 ≤ t ≤ bn/bd`. The proofs are in `Mathri.Asinh.F32.CR.CellPoly.NearReal`.
-/
module

public import Mathri.Log.F32.CR.Cell

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly

open Mathri.F32
open Mathri.Log.F32.CR (wordQ wordOK)

/-- `2^200·g25 n`, an integer. -/
def g25s (n : ℕ) : ℕ :=
  if n < 2 ^ 24 then n * 2 ^ 50 else (2 ^ 24 + n % 2 ^ 24) * 2 ^ (n / 2 ^ 24 + 49)

/-- An input word `w`, the cell `c` of its result, the cell's ends `lo·2^-48` and `hi·2^-48`, and
`2^96·e^(±g)` enclosed at the ends: `(pl, ph)` of `e^g` and `(ql, qh)` of `e^-g` at `lo`, primed
at `hi`. For `tanh`, `(pl, ph)` and `(pl', ph')` enclose `2^96·e^(2g)`. -/
structure DCell where
  w : ℕ
  c : ℕ
  lo : ℕ
  hi : ℕ
  pl : ℕ
  ph : ℕ
  ql : ℕ
  qh : ℕ
  pl' : ℕ
  ph' : ℕ
  ql' : ℕ
  qh' : ℕ

/-- `G(lo + t) < xn/xd < G(hi - t)` for `0 ≤ t ≤ bn/bd`, `G = cosh` when `sg`, else `sinh`, from
`1 + t ≤ e^t ≤ 1 + t + t²` and `1 - t ≤ e^-t ≤ 1 - t + t²`. -/
def hcellOK (sg : Bool) (c : DCell) (xn xd bn bd : ℕ) : Bool :=
  let D := bd * bd
  let U := bd * bd + bn * bd + bn * bn
  let Dm := bd * bd - bn * bd
  let V := bd * bd + bn * bn - bn * bd
  let Up := bd * bd + bn * bd
  Nat.ble (2 * bn) bd && Nat.blt 0 xd && Nat.blt 0 bd && Nat.blt 0 c.lo &&
    expOK 96 false c.lo 0 0 c.pl c.ph && expOK 96 true c.lo 0 0 c.ql c.qh &&
    expOK 96 false c.hi 0 0 c.pl' c.ph' && expOK 96 true c.hi 0 0 c.ql' c.qh' &&
    if sg then
      Nat.blt ((c.ph * U + c.qh * V) * xd) (2 ^ 97 * xn * D) &&
        Nat.blt (2 ^ 97 * xn * D) ((c.pl' * Dm + c.ql' * Up) * xd)
    else
      Nat.blt (c.ph * U * xd) (2 ^ 97 * xn * D + c.ql * Dm * xd) &&
        Nat.blt (2 ^ 97 * xn * D + c.qh' * U * xd) (c.pl' * Dm * xd)

/-- `tanh(lo + t) < xn/xd < tanh(hi - t)` for `0 ≤ t ≤ bn/bd`, from `e^(2t) ≤ 1 + 2t + 4t²` and
`1 - 2t ≤ e^(-2t)`: `(1 - x)·(e^(2g) + 1)` against `2`. -/
def tcellOK (c : DCell) (xn xd bn bd : ℕ) : Bool :=
  let D := bd * bd
  let U := bd * bd + 2 * bn * bd + 4 * bn * bn
  let Dm := bd * bd - 2 * bn * bd
  Nat.ble (4 * bn) bd && Nat.blt xn xd && Nat.blt 0 bd && Nat.blt 0 c.lo &&
    expOK 96 false (2 * c.lo) 0 0 c.pl c.ph && expOK 96 false (2 * c.hi) 0 0 c.pl' c.ph' &&
    Nat.blt ((xd - xn) * (c.ph * U + 2 ^ 96 * D)) (2 * 2 ^ 96 * D * xd) &&
    Nat.blt (2 * 2 ^ 96 * D * xd) ((xd - xn) * (c.pl' * Dm + 2 ^ 96 * D))

/-- The check of `asinh` (`fn = 0`), `acosh` (`1`) or `atanh` (`2`). -/
def dcellOK (fn : ℕ) (c : DCell) (xn xd bn bd : ℕ) : Bool :=
  match fn with
  | 0 => hcellOK false c xn xd bn bd
  | 1 => hcellOK true c xn xd bn bd
  | _ => tcellOK c xn xd bn bd

/-- The ends of the cell `c`: `lo·2^-48 = g25 c`, `hi·2^-48 = g25 (c + 1)`. -/
def cellAt (c : DCell) : Bool := c.lo * 2 ^ 152 == g25s c.c && c.hi * 2 ^ 152 == g25s (c.c + 1)

/-- A listed input: `F(x)` lies strictly inside its listed cell. -/
def listedOK (fn : ℕ) (near : List (ℕ × ℕ)) (c : DCell) : Bool :=
  wordOK c.w && cellAt c && near.lookup c.w == some c.c &&
    dcellOK fn c (wordQ c.w).1 (wordQ c.w).2 0 1

/-- Any other input: `F(x) ± t` lie in the cell for `t ≤ 3·2^-50·hi·2^-48`, so `F(x) ± 3·2^-50·F(x)`
do. -/
def goodOK (fn : ℕ) (c : DCell) : Bool :=
  wordOK c.w && cellAt c && dcellOK fn c (wordQ c.w).1 (wordQ c.w).2 (3 * c.hi) (2 ^ 98)

end Mathri.Asinh.F32.CR.CellPoly
