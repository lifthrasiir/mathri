/-
The accurate path of the correctly rounded binary64 `tgamma`: `|Γ(x)| = 2^(L/log 2)`, `L` the
value of `Mathri.Lgamma.lgL` (`log |Γ(x)|` within `2^-136`, the exponent `E = 0` below `2^52`), by
`pow`'s exponential (`Mathri.Pow.paExp`), then the cell of the grid `Mathri.F64.g54` holding it.

Below `2^-106` in magnitude `tgamma` takes no logarithm: `Γ(x) = 1/x - γ + O(x)`, and `1/x` is at a
relative distance of at least `2^-106` from the grid unless `x = ±2^k` (`tgTiny`, proved in
`Tiny.lean`; `tgCellA` in `AccOut.lean`).
-/
module

public import Mathri.Lgamma.F64.CR.Acc
public import Mathri.Pow.F64.CR.AccCheck
public import Mathri.Tgamma.F64.CR.TMD

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Lgamma

/-- `Toff = (L/log 2 + 2048)·2^256` from `V = L·2^192` (`iln2W = ⌊2^255/log 2⌋`). -/
def tgToff (V : ℤ) : ℕ := (V * iln2W / 2 ^ 191 + 2048 * 2 ^ 256).toNat

/-- The half-width of the tested interval around `N = 2^256 + R`, in units of `2^-256`: the
relative `2^-124` of `N < 2^257`. -/
def tgEU : ℕ := 2 ^ 133

/-- The cell of `|Γ(x)| = 2^(ie' - 2048)·N/2^256` (`N = 2^256 + R`), `und` when `N ± tgEU` lie in
different cells, `2047·2^53` from `2^1024` on. -/
def tgOut (R ie' : ℕ) : ℕ :=
  if 3072 ≤ ie' then 2047 * 2 ^ 53
  else
    let N := 2 ^ 256 + R
    -- normal: (ie + 1022)·2^53 + ⌊N/2^203⌋; subnormal: ⌊N·2^(ie + 1075 - 256)⌋
    let sh := if 1026 ≤ ie' then 203 else 203 + (1026 - ie')
    let hi := (N + tgEU) / 2 ^ sh
    let lo := (N - tgEU) / 2 ^ sh
    if hi ≠ lo then und
    else (if 1026 ≤ ie' then (ie' - 1026) * 2 ^ 53 else 0) + lo

/-- The cell of `|Γ(x)|` from `V` (`L·2^192`, `E = 0`). -/
def tgCellA (D : Pow.PAccData) (V : ℤ) : ℕ :=
  let T := tgToff V
  tgOut (Pow.paExp D T) (T / 2 ^ 256)

/-- `|x| < 2^-106`, `x = ±M·2^e` (`M < 2^53`): the cell of `|Γ(x)|`. `1/|x| = 2^-e/M`; for `M` a
power of two `|Γ(x)|` is just below `2^-e/M` for `x > 0` and just above for `x < 0`; otherwise
`q = ⌊2^(k + 53 - e)/M⌋` (`k` such that `q` has 54 bits) gives the cell, and `|Γ(x) - 1/x|`
moves it nowhere (`tgTiny_spec`). At `x = 2^-1024`, `Γ(x)` is just below `2^1024`: the last
finite cell. -/
def tgTiny (neg : Bool) (M : ℕ) (e : ℤ) : ℕ :=
  let p := Nat.log2 M
  if M = 2 ^ p then
    -- 1/|x| = 2^(-e - p), at the bottom of the binade -e - p
    let B := -e - (p : ℤ)
    if 1024 < B then 2047 * 2 ^ 53
    else ((B + 1022) * 2 ^ 53 + 2 ^ 53).toNat - (if neg then 0 else 1)
  else
    -- 2^(-e - p - 1) < 1/|x| < 2^(-e - p): binade B = -e - p - 1
    let B := -e - (p : ℤ) - 1
    if 1024 ≤ B then 2047 * 2 ^ 53
    else (B + 1022).toNat * 2 ^ 53 + 2 ^ (p + 54) / M

end Mathri.Tgamma
