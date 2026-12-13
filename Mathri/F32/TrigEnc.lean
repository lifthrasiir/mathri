/-
Enclosures of `cos` and `sin` at `n·2^-48`, checked by Lean's kernel (`trigOK`): the Taylor sum of
`e^(iθ)` to `trigK` terms, in exact integers split by `m % 4`, with the remainder of
`Complex.exp_bound'`. The real statements are `Mathri.F32.trigOK_sound` and `trigListOK_sound`
(`Mathri.F32.TrigEncReal`).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathri.F32.LaneRot

@[expose] public section

namespace Mathri.F32

open Finset

/-- The number of Taylor terms. -/
def trigK : ℕ := 48

/-- The `m`-th Taylor term of `e^(iθ)`, `θ = n·2^-48`, without `i^m`, times `trigK!·2^(48·trigK)`. -/
def tterm (n m : ℕ) : ℕ := n ^ m * 2 ^ (48 * (trigK - m)) * (trigK.factorial / m.factorial)

/-- The terms `m < trigK` with `m % 4 = r`. -/
def tpart (n r : ℕ) : ℕ := ∑ m ∈ range trigK, if m % 4 = r then tterm n m else 0

/-- The common denominator `trigK!·2^(48·trigK)`. -/
def tden : ℕ := trigK.factorial * 2 ^ (48 * trigK)

/-- `clo ≤ 2^P·cos θ·2^kn/2^kp ≤ chi` and `slo ≤ 2^P·sin θ·2^kn/2^kp ≤ shi`, `θ = n·2^-48`, for
`θ ≤ (trigK + 1)/2`. -/
def trigOK (P n kp kn clo chi slo shi : ℕ) : Bool :=
  let num := 2 ^ (P + kn)
  let den := tden * 2 ^ kp
  let R := 2 * n ^ trigK
  Nat.ble (2 * n) ((trigK + 1) * 2 ^ 48) &&
    Nat.ble (clo * den + num * (tpart n 2 + R)) (num * tpart n 0) &&
    Nat.ble (num * (tpart n 0 + R)) (chi * den + num * tpart n 2) &&
    Nat.ble (slo * den + num * (tpart n 3 + R)) (num * tpart n 1) &&
    Nat.ble (num * (tpart n 1 + R)) (shi * den + num * tpart n 3)

/-- `trigOK` with `-cos θ` in place of `cos θ`: `clo ≤ -2^P·cos θ·2^kn/2^kp ≤ chi`. -/
def trigNOK (P n kp kn clo chi slo shi : ℕ) : Bool :=
  let num := 2 ^ (P + kn)
  let den := tden * 2 ^ kp
  let R := 2 * n ^ trigK
  Nat.ble (2 * n) ((trigK + 1) * 2 ^ 48) &&
    Nat.ble (clo * den + num * (tpart n 0 + R)) (num * tpart n 2) &&
    Nat.ble (num * (tpart n 2 + R)) (chi * den + num * tpart n 0) &&
    Nat.ble (slo * den + num * (tpart n 3 + R)) (num * tpart n 1) &&
    Nat.ble (num * (tpart n 1 + R)) (shi * den + num * tpart n 3)

/-- `trigOK` of the enclosures `q`. -/
def trigQ (P n kp kn : ℕ) (q : Mathri.LaneGeo.RQ) : Bool := trigOK P n kp kn q.cLo q.cHi q.sLo q.sHi

/-- The enclosures `cs` at `n`, `2n`, `4n`, …. -/
def trigListOK (P : ℕ) : ℕ → List Mathri.LaneGeo.RQ → Bool
  | _, [] => true
  | n, c :: cs => trigQ P n 0 0 c && trigListOK P (2 * n) cs

end Mathri.F32
