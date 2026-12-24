/-
The accurate path of the correctly rounded binary64 `lgamma` and `tgamma`, as a model on integers:
`L = log |Γ(x)|` in fixed point `2^-192` (`V·2^E`, `V` a signed integer below `2^255`), then the
cell of the grid of binary64 values and midpoints (`Mathri.F64.g54`) holding `|L|` (`lgOut`), or
`|Γ(x)| = 2^(L/log 2)` by `pow`'s exponential and its cell (`Mathri.Tgamma.tgOut`).

Every product is truncated toward zero (`fmul`); Horner's scheme `fhor`. On `x` (`n = round(x)`,
`t = x - n`, `y = -x`):

    x in a zero cell (p0's 28 negative zeros):  kw + u·B(u),  u = (x - c)·2^s          (zEval)
    32 ≤ x:              Stirling: y·(log y - 1) - B, B = log y/2 - log(2π)/2 - S(1/y)   (stirV)
    1/2 ≤ x < 32:        the cell of x                                                   (gEval)
    |x| < 1/2:           the cell of 1 + x, minus log |x|
    x ≤ -1/2:            C(1 + t) + C(1 - t) - log |t| - log y - log Γ(y),  log Γ(y) from the
                         cell of y, or Stirling from 32 on

`log` of a binary64 is `pow`'s accurate logarithm (`Mathri.Pow.paLog`, `log2·2^320` within
`2^43`), times `log 2`. Above `2^52` Stirling's value is `V·2^E`, `E` the exponent of `x`'s last
bit; elsewhere `E = 0`.

The cells are checked by `Mathri.Lgamma.GCellA.ok` (`AccCell.lean`), the zero cells by `ZCellA.ok`
(`AccZero.lean`), Stirling's remainder by `Mathri.Real.StirlingK`.
-/
module

public import Mathri.Lgamma.F64.CR.AccData
public import Mathri.Pow.F64.CR.Acc
public import Mathri.F64.Cell
public import Mathri.Lgamma.Spec

@[expose] public section

namespace Mathri.Lgamma

/-! ## Fixed point -/

/-- The product in fixed point `2^-192`, truncated toward zero. -/
def fmul (a b : ℤ) : ℤ := (a * b).tdiv (2 ^ 192)

/-- Horner's scheme in `z`: `a₀ + z·(a₁ + z·(…))`, every product truncated. -/
def fhor (z : ℤ) : List ℤ → ℤ
  | [] => 0
  | [a] => a
  | a :: a' :: as => a + fmul z (fhor z (a' :: as))

/-- The fixed point of a binary64 `±M·2^e`, truncated toward zero below `2^-192`. -/
def ofME (neg : Bool) (M : ℕ) (e : ℤ) : ℤ :=
  let v : ℤ :=
    if 0 ≤ e + 192 then (M * 2 ^ (e + 192).toNat : ℕ) else (M / 2 ^ (-(e + 192)).toNat : ℕ)
  if neg then -v else v

/-! ## The cells of `log Γ` -/

/-- The cell of `a` (fixed point, `2^191 ≤ a < 33·2^192`): its index `k = 8(e + 1) + i` and
`z = a - c`, `c = 2^e·(1 + i/8)`, `i = round(8·(a/2^e - 1))` (`i = 8` is the next binade's `0`). -/
def gIdx (a : ℕ) : ℕ × ℤ :=
  let p := Nat.log2 a
  let v := a / 2 ^ (p - 4) - 16
  let i := (v + 1) / 2
  let e : ℕ := if i = 8 then p + 1 - 191 else p - 191
  let i' := if i = 8 then 0 else i
  (8 * e + i', (a : ℤ) - ((8 + i') * 2 ^ (e + 188) : ℕ))

/-- `log Γ(a/2^192)·2^192` from the cell of `a`. -/
def gEval (a : ℕ) : ℤ :=
  fhor (gIdx a).2 ((F64.CR.AccData.gcells.getD (gIdx a).1 ⟨0, 0, [], 0, 0, 0, 0, 0⟩).A)

/-! ## Logarithms -/

/-- `⌊log 2·2^256⌋`. -/
def ln2W : ℤ := F64.CR.AccData.consts.getD 1 0

/-- `⌊2^255/log 2⌋`. -/
def iln2W : ℤ := F64.CR.AccData.consts.getD 2 0

/-- `log(2π)/2·2^192`. -/
def hl2piW : ℤ := F64.CR.AccData.consts.getD 0 0

/-- `log v·2^192` of the binary64 `v > 0` whose word `pow`'s logarithm takes is `W`
(`Mathri.Log2.l64AccW`): `S1 - S2 ≈ log2 v·2^320`, cut to `2^-192`, times `log 2`. -/
def lnW (D : Pow.PAccData) (W : ℕ) : ℤ :=
  let S := Pow.paLog D W
  ((((S.1 : ℤ) - S.2).tdiv (2 ^ 128)) * ln2W).tdiv (2 ^ 256)

/-! ## Stirling's series -/

/-- Newton's step for `ρ ≈ 2^244/M`: `ρ + ρ·(2^244 - M·ρ)/2^244`, the product on `ρ/2^96`. -/
def newt (M ρ : ℕ) : ℕ :=
  let e : ℤ := 2 ^ 244 - (M * ρ : ℕ)
  let d : ℤ := ((ρ / 2 ^ 96 : ℕ) * e).tdiv (2 ^ 148)
  (ρ + d).toNat

/-- Stirling's value at `y = M·2^E` (`M < 2^53`, `32 ≤ y`), from `ρ₀ ≈ 2^244/M` (the word of
`RN(1/y)`, scaled), with `L = V·2^E'`: `L = y·(log y - 1) ∓ log y/2 + log(2π)/2 + S(1/y)`, `-` for
`log Γ(y)` and `+` for `log Γ(1 + y)` (`plus`). `ly = log y·2^192`. -/
def stirV (M : ℕ) (E : ℤ) (ρ₀ : ℕ) (ly : ℤ) (plus : Bool) : ℤ × ℕ :=
  let ρ := newt M (newt M ρ₀)
  let r : ℤ := if E + 52 < 256 then (ρ / 2 ^ (E + 52).toNat : ℕ) else 0
  let u := fmul r r
  let S := fmul r (fhor u F64.CR.AccData.stir)
  let half := ly.tdiv 2
  let B := (if plus then -half else half) - (hl2piW + S)
  let MA : ℤ := M * (ly - 2 ^ 192)
  if E ≤ 0 then ((MA * 2 ^ (192 + E).toNat).tdiv (2 ^ 192) - B, 0)
  else (MA - (B * (if E ≤ 192 then 2 ^ (192 - E).toNat else 0)).tdiv (2 ^ 192), E.toNat)

/-! ## The zero cells -/

/-- A zero cell `[s, C, ρ, kw, b₁, …]` at `x = ±M·2^e`: `u = x·2^s - C/2^192` in fixed point,
`none` when `|u| > ρ`, else `kw + u·B(u)`. -/
def zEval (z : List ℤ) (xf : ℤ) : Option ℤ :=
  let s := (z.getD 0 0).toNat
  let u := xf * 2 ^ s - z.getD 1 0
  if (z.getD 2 0) < |u| then none
  else some (z.getD 3 0 + fmul u (fhor u (z.drop 4)))

/-! ## `log |Γ(x)|` -/

/-- `(sign, M, e)` of the binary64 word `w`: `±M·2^e`. -/
def wME (w : ℕ) : Bool × ℕ × ℤ :=
  let be := w / 2 ^ 52 % 2048
  (decide (2 ^ 63 ≤ w), w % 2 ^ 52 + (if be = 0 then 0 else 2 ^ 52), (max be 1 : ℕ) - 1075)

/-- The fixed point of the binary64 word `w`. -/
def wFix (w : ℕ) : ℤ := ofME (wME w).1 (wME w).2.1 (wME w).2.2

/-- The path of `x` (`Mathri.Lgamma.lgL`). -/
inductive LPath | zero | stir | cell | small | refl
  deriving DecidableEq

/-- `log |Γ(x)| ≈ V·2^(E - 192)` (`(V, E)`), from the words of `x`, of `t = x - round(x)` and of
`y = -x` (all exact in binary64), `ρx` and `ρy` the words of `RN(1/x)` and `RN(1/y)` scaled to
`2^244/M`, and `ln` the logarithm of a positive binary64 word (`lnW`). -/
def lgL (ln : ℕ → ℤ) (wx wt wy ρx ρy : ℕ) : LPath × ℤ × ℕ :=
  let x := wFix wx
  let zc := (F64.CR.AccData.zcells.filterMap fun z => zEval z x).head?
  match zc with
  | some v => (.zero, v, 0)
  | none =>
    if 32 * 2 ^ 192 ≤ x then
      let r := stirV (wME wx).2.1 (wME wx).2.2 ρx (ln wx) false
      (.stir, r.1, r.2)
    else if 2 ^ 191 ≤ x then (.cell, gEval x.toNat, 0)
    else if -2 ^ 191 < x then (.small, gEval (2 ^ 192 + x).toNat - ln (wx % 2 ^ 63), 0)
    else
      let t := wFix wt
      let lg : ℤ :=
        if 32 * 2 ^ 192 ≤ -x then
          (stirV (wME wy).2.1 (wME wy).2.2 ρy (ln wy) true).1
        else gEval (2 ^ 192 - x).toNat
      (.refl, gEval (2 ^ 192 + t).toNat + gEval (2 ^ 192 - t).toNat - ln (wt % 2 ^ 63) - lg, 0)

/-! ## The undecided word and the output -/

/-- The word that the accurate path returns when it cannot decide. -/
def und : ℕ := 2 ^ 64 - 1

/-- The cell of `|V|·2^(E-192)` in the grid `g54`, with the margin `2^-124` of `|V|`; `und` when
the interval `|V| ± 2^(p - 124)` (`p` the leading bit of `|V|`) meets a point of the grid. -/
def lgOut (V : ℤ) (E : ℕ) : ℕ :=
  let a := V.natAbs
  let p := Nat.log2 a
  let B : ℤ := (p : ℤ) + E - 192
  if p < 124 then und
  else if 1024 ≤ B then 2047 * 2 ^ 53
  else
    let hi := (a + 2 ^ (p - 124)) / 2 ^ (p - 53)
    let lo := (a - 2 ^ (p - 124)) / 2 ^ (p - 53)
    if hi ≠ lo then und else (B + 1022).toNat * 2 ^ 53 + lo

end Mathri.Lgamma
