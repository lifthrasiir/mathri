/-
The direct checks of single inputs of `Mathri.TMD.asinf_cell` and `Mathri.TMD.acosf_cell`: by
enclosures of `cos` and `sin` at the ends `θ = g25 n`, `θ' = g25 (n+1)` of the cell `n`
(`Mathri.F32.trigOK`), `arcsin x` (`arccos x`) lies strictly between `θ + δ` and `θ' - δ'`, since
`sin` is increasing on `[0, π/2]` and `cos` decreasing on `[0, π]`.

* Without margin (`mg = false`), `δ = δ' = 0`: the proof of a listed input, inside its cell.
* With the margin (`mg = true`), `δ = θ/(2^49 - 1)` and `δ' = θ'/(2^49 + 1)`: the value widened by
  `2^-49` of itself stays inside the cell. These are inputs whose lanes are flagged, but which the
  axioms do not list. The steps `δ` are not multiples of `2^-48`, so the checks bound `sin` and `cos`
  at `θ + δ` and `θ' - δ'` by their tangents at `θ` and `θ'`, with `δ^2/2` for the curvature.

* `g25N48`: the point `g25 n` in units of `2^-48`.
* `scellOK`: `asinf`, positive inputs.
* `ccellOK`: `acosf`, both signs, with `-cos` enclosed past `π/2`; `csegOK`, a segment of inputs
  near `π/2`, all in one cell with the margin.

What they say about real numbers is `Mathri.Atan.F32.CR.CellPoly.CellTrigReal`.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.F32.TrigEnc

@[expose] public section

open Mathri.Log.F32.CR (wordQ wordOK)

namespace Mathri.Atan.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo

/-- The point `g25 n` of the 25-bit grid times `2^48`, for `n ≥ 103·2^24` (`g25N48_eq`). -/
def g25N48 (n : ℕ) : ℕ := (2 ^ 24 + n % 2 ^ 24) * 2 ^ (n / 2 ^ 24 - 103)

/-- `δ = dl/DL` below. -/
def DL : ℕ := 2 ^ 48 * (2 ^ 49 - 1)
/-- `δ' = du/DU` above. -/
def DU : ℕ := 2 ^ 48 * (2 ^ 49 + 1)

/-- The numerator of the step from `g25 n`: `g25N48 n` with the margin, else `0`. -/
def mgN (mg : Bool) (n : ℕ) : ℕ := if mg then g25N48 n else 0

/-- An input `w` of `asinf`, its cell `n`, whether the margin is checked, and `2^96·cos`, `2^96·sin`
enclosed at `g25 n` (`lo`) and `g25 (n+1)` (`hi`). -/
structure SCell where
  w : ℕ
  n : ℕ
  mg : Bool
  lo : RQ
  hi : RQ

/-- `sin(θ + δ) < x < sin(θ' - δ')`, `x = xn/xd`, by `sin(θ + δ) ≤ sin θ + δ·cos θ` and
`sin(θ' - δ') ≥ sin θ' - δ'·cos θ' - δ'^2/2`, with `θ + δ ≤ 3/2` and `θ' ≤ 3/2`. -/
def scellOKx (c : SCell) (xn xd : ℕ) : Bool :=
  Nat.ble (103 * 2 ^ 24) c.n && Nat.ble (2 ^ 49 * g25N48 c.n) ((2 ^ 49 - 1) * (3 * 2 ^ 47)) &&
    Nat.ble (g25N48 (c.n + 1)) (3 * 2 ^ 47) && Nat.blt 0 xd &&
    trigQ 96 (g25N48 c.n) 0 0 c.lo && trigQ 96 (g25N48 (c.n + 1)) 0 0 c.hi &&
    Nat.blt ((c.lo.sHi * DL + mgN c.mg c.n * c.lo.cHi) * xd) (2 ^ 96 * DL * xn) &&
    Nat.blt (2 ^ 97 * DU ^ 2 * xn +
        (2 * mgN c.mg (c.n + 1) * c.hi.cHi * DU + 2 ^ 96 * mgN c.mg (c.n + 1) ^ 2) * xd)
      (2 * c.hi.sLo * DU ^ 2 * xd)

/-- A positive input of `asinf`: `arcsin x` lies strictly between `θ + δ` and `θ' - δ'`. -/
def scellOK (c : SCell) : Bool := wordOK c.w && scellOKx c (wordQ c.w).1 (wordQ c.w).2

/-- The enclosures `q` of `cos` (or `-cos`, when `neg`) and `sin` at `n·2^-48`. -/
def trigS (neg : Bool) (n : ℕ) (q : RQ) : Bool :=
  if neg then trigNOK 96 n 0 0 q.cLo q.cHi q.sLo q.sHi else trigQ 96 n 0 0 q

/-- The lower bound of `2^96·cos θ` from the enclosure `q` of `2^96·cos θ` (or of `-2^96·cos θ`,
when `neg`). -/
def cosLo (neg : Bool) (q : RQ) : ℤ := if neg then -(q.cHi : ℤ) else q.cLo

/-- The upper bound of `2^96·cos θ`. -/
def cosHi (neg : Bool) (q : RQ) : ℤ := if neg then -(q.cLo : ℤ) else q.cHi

/-- An input `w` of `acosf`, its cell `n`, whether the margin is checked, and `2^96·cos` (or
`-2^96·cos`, when `nlo`, `nhi`) and `2^96·sin` enclosed at `g25 n` (`lo`) and `g25 (n+1)` (`hi`). -/
structure CCell where
  w : ℕ
  n : ℕ
  mg : Bool
  nlo : Bool
  lo : RQ
  nhi : Bool
  hi : RQ

/-- `cos(θ' - δ') < X2/xd2` and `X1/xd1 < cos(θ + δ)`, by `cos(θ + δ) ≥ cos θ - δ·sin θ - δ^2/2` and
`cos(θ' - δ') ≤ cos θ' + δ'·sin θ' + δ'^2/2`, with `θ + δ ≤ 3` and `θ' ≤ 3`: every `x` between them
has `θ + δ < arccos x < θ' - δ'`. -/
def ccellOK2 (c : CCell) (X1 : ℤ) (xd1 : ℕ) (X2 : ℤ) (xd2 : ℕ) : Bool :=
  Nat.ble (103 * 2 ^ 24) c.n && Nat.ble (2 ^ 49 * g25N48 c.n) ((2 ^ 49 - 1) * (3 * 2 ^ 48)) &&
    Nat.ble (g25N48 (c.n + 1)) (3 * 2 ^ 48) && Nat.blt 0 xd1 && Nat.blt 0 xd2 &&
    trigS c.nlo (g25N48 c.n) c.lo && trigS c.nhi (g25N48 (c.n + 1)) c.hi &&
    decide (2 ^ 97 * (DL : ℤ) ^ 2 * X1 <
      (2 * cosLo c.nlo c.lo * DL ^ 2 - 2 * (mgN c.mg c.n : ℤ) * c.lo.sHi * DL -
        2 ^ 96 * (mgN c.mg c.n : ℤ) ^ 2) * xd1) &&
    decide ((2 * cosHi c.nhi c.hi * DU ^ 2 + 2 * (mgN c.mg (c.n + 1) : ℤ) * c.hi.sHi * DU +
        2 ^ 96 * (mgN c.mg (c.n + 1) : ℤ) ^ 2) * xd2 < 2 ^ 97 * (DU : ℤ) ^ 2 * X2)

/-- `cos(θ' - δ') < x < cos(θ + δ)`, `x = X/xd`. -/
def ccellOKx (c : CCell) (X : ℤ) (xd : ℕ) : Bool := ccellOK2 c X xd X xd

/-- An input of `acosf`, of either sign: `arccos x` lies strictly between `θ + δ` and `θ' - δ'`. -/
def ccellOK (c : CCell) : Bool :=
  Mathri.F32.decodes c.w ((if Nat.ble (2 ^ 31) c.w then -1 else 1) * (wordQ (c.w % 2 ^ 31)).1 /
      (wordQ (c.w % 2 ^ 31)).2) &&
    ccellOKx c ((if Nat.ble (2 ^ 31) c.w then -1 else 1) * ((wordQ (c.w % 2 ^ 31)).1 : ℤ))
      (wordQ (c.w % 2 ^ 31)).2

/-- A segment of inputs of `acosf` near `π/2`: the words of `|x|` from `alo` to `ahi` (normal), of the
sign `neg`, all with `arccos x` in the cell `c.n` with the margin (`c.mg`; `c.w` unused). -/
structure CSeg where
  neg : Bool
  alo : ℕ
  ahi : ℕ
  c : CCell

/-- The ends of a segment: `x` from `-|ahi|` to `-|alo|`, or from `|alo|` to `|ahi|`. -/
def csegOK (s : CSeg) : Bool :=
  wordOK s.alo && wordOK s.ahi && Nat.ble (2 ^ 23) s.alo && Nat.blt s.ahi (2 ^ 31) && s.c.mg &&
    (if s.neg then
      ccellOK2 s.c (-((wordQ s.alo).1 : ℤ)) (wordQ s.alo).2 (-((wordQ s.ahi).1 : ℤ)) (wordQ s.ahi).2
    else ccellOK2 s.c (wordQ s.ahi).1 (wordQ s.ahi).2 (wordQ s.alo).1 (wordQ s.alo).2)


/-- The segments `segs`, in order, with every word between them (from `a0` up to `H`) listed. -/
def segCover (listed : ℕ → Bool) : ℕ → List CSeg → ℕ → Bool
  | a0, [], H => (List.range' a0 (H + 1 - a0)).all listed
  | a0, s :: ss, H => (List.range' a0 (s.alo - a0)).all listed && Nat.ble a0 s.alo &&
      segCover listed (s.ahi + 1) ss H

end Mathri.Atan.F32.CR.CellPoly
