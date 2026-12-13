/-
Enclosures of `cos(πt)` and `sin(πt)` at `t = n·2^-s ≤ 1/2`, checked by Lean's kernel (`trigPiOK`):
the Taylor sums of `Mathri.F32.trigOK` at `θ = N·2^-T`, `T = s + 230`, evaluated at both ends of
`π·t ∈ [n·piLo, n·piHi]·2^-T` (`Mathri.Real.piLo`, `piHi`), where `cos` falls and `sin` rises. The
real statements are in `Mathri.Pi.F32.CR.PiEncReal`.
-/
module

public import Mathri.F32.TrigEnc

@[expose] public section

namespace Mathri.Pi.F32.CR

open Finset Mathri.F32

/-- The `m`-th Taylor term of `e^(iθ)`, `θ = n·2^-T`, without `i^m`, times `trigK!·2^(T·trigK)`. -/
def ttermT (T n m : ℕ) : ℕ := n ^ m * 2 ^ (T * (trigK - m)) * (trigK.factorial / m.factorial)

/-- The terms `m < trigK` with `m % 4 = r`. -/
def tpartT (T n r : ℕ) : ℕ := ∑ m ∈ range trigK, if m % 4 = r then ttermT T n m else 0

/-- The common denominator `trigK!·2^(T·trigK)`. -/
def tdenT (T : ℕ) : ℕ := trigK.factorial * 2 ^ (T * trigK)

/-- The numerators of `Mathri.Real.piLo` and `piHi` over `2^230`. -/
def piLoN : ℕ := 5420618905004357163313551884557751754721900482898837774377646313875002
def piHiN : ℕ := 5420618905004357163313551884557751754721900482898837774377646313875005

/-- `clo ≤ 2^P·cos(πt)·2^kn/2^kp ≤ chi` and `slo ≤ 2^P·sin(πt)·2^kn/2^kp ≤ shi`, `t = n·2^-s`,
for `π·t < π/2` (`n·piHi < 2^s·piLo/2`). -/
def trigPiOK (P s n kp kn clo chi slo shi : ℕ) : Bool :=
  let T := s + 230
  let nl := n * piLoN
  let nh := n * piHiN
  let num := 2 ^ (P + kn)
  let den := tdenT T * 2 ^ kp
  Nat.ble (2 * nh) (2 ^ s * piLoN) &&
    Nat.ble (clo * den + num * (tpartT T nh 2 + 2 * nh ^ trigK)) (num * tpartT T nh 0) &&
    Nat.ble (num * (tpartT T nl 0 + 2 * nl ^ trigK)) (chi * den + num * tpartT T nl 2) &&
    Nat.ble (slo * den + num * (tpartT T nl 3 + 2 * nl ^ trigK)) (num * tpartT T nl 1) &&
    Nat.ble (num * (tpartT T nh 1 + 2 * nh ^ trigK)) (shi * den + num * tpartT T nh 3)

/-- `trigPiOK` (`cos`, then `sin`), or with the roles swapped when `sw` (`sin`, then `cos`). -/
def trigPiSt : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | true, P, s, n, kp, kn, a, b, c, d => trigPiOK P s n kp kn c d a b
  | false, P, s, n, kp, kn, a, b, c, d => trigPiOK P s n kp kn a b c d

/-- `trigPiOK` of the enclosures `q`. -/
def trigPiQ (P s n : ℕ) (q : Mathri.LaneGeo.RQ) : Bool := trigPiOK P s n 0 0 q.cLo q.cHi q.sLo q.sHi

/-- The enclosures `cs` at `t = n·2^-s`, `2t`, `4t`, …. -/
def trigPiListOK (P s : ℕ) : ℕ → List Mathri.LaneGeo.RQ → Bool
  | _, [] => true
  | n, c :: cs => trigPiQ P s n c && trigPiListOK P s (2 * n) cs

end Mathri.Pi.F32.CR
