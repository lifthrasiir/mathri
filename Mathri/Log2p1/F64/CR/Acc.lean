/-
The accurate paths of the correctly rounded binary64 `log2p1`, as models on natural numbers, on
the data of the binary64 `log2_cr` (`Mathri.Log2.L64AccData`: `Rn`, `Λ`, the coefficients `C`).

* `|x| < 2^-8` (`lpAccS`, on the word `w` of `x`, sign `s`, exponent field `E`, fraction `m`):
  - `E = 0` (subnormal): `Q = ⌊(m·Cs + 2^127)/2^128⌋`, `Cs = 2·C₁ - 3 ≈ 2^128/log 2`, rounded
    half up on the subnormal grid; the word is `Q` with the sign `s`.
  - `E > 0`: `mx = 2^52 + m`, `a = ⌊|x|·2^128⌋` (`mx` shifted by `E - 947`), log2's Horner
    `H = l64Hor s a C ≈ 2^127·log2(1 + x)/x`, and `M = 2·mx·H ≈ |log2(1 + x)|·2^(1203 - E)`:
    the word of `±RN(M/2^224)` (`Mathri.F64.c64Bits`) with its exponent field raised by `E - 979`.
* `|x| ≥ 2^-8` (`lpAccM`, on the words `wX`, `wT` of `X + T = 1 + x`, `Mathri.Log1p.log1pT`): log2's
  reduction of `X` (`Mathri.Log2.l64AccRed`: `k + 2048`, `j`, `Z = z·2^53`, `X = 2^k·z`), and
  `w = (X + T)·R/2^k - 1` at `2^-128`: `P·2^32 ± Tq - 2^128`, `P = Z·Rn[j]` exact,
  `Tq = ⌊|T|·Rn[j]·2^(85 - k)⌋` (`lpTq`, by `2^S` with `S = E_T + 1155 - (k + 2048)`, `0` below);
  then log2's Horner, `M`, `S1`, `S2` and output (`Mathri.Log2.l64Out`).
-/
module

public import Mathri.Log2.F64.CR.Acc

@[expose] public section

namespace Mathri.Log2p1

open Mathri.Log2 Mathri.Exp2

/-- `⌊|T|·Rn·2^(85 - k)⌋` from the word `wT` of `T` (normal or zero) and `K = k + 2048`. -/
def lpTq (Rn K wT : ℕ) : ℕ :=
  if wT / 2 ^ 52 % 2048 + 1155 < K then 0
  else (2 ^ 52 + wT % 2 ^ 52) * Rn * 2 ^ (wT / 2 ^ 52 % 2048 + 1155 - K) / 2 ^ 97

/-- `|w|·2^128` (truncated) and the sign of `w` from `P·2^32 ± Tq`. -/
def lpW64 (P Tq : ℕ) (sT : Bool) : ℕ × Bool :=
  let Ap := P * 2 ^ 32 + (if sT then 0 else Tq)
  let Am := 2 ^ 128 + (if sT then Tq else 0)
  if Ap < Am then (Am - Ap, true) else (Ap - Am, false)

/-- `S1`, `S2` from `k + 2048`, `j` and `(a, neg)`. -/
def lpS (D : L64AccData) (K j : ℕ) (aw : ℕ × Bool) : ℕ × ℕ :=
  let M := 2 * (aw.1 * l64Hor aw.2 aw.1 D.C)
  (K * 2 ^ 256 + D.Lam.getD j 0 + (if aw.2 then 0 else M), 2049 * 2 ^ 256 + (if aw.2 then M else 0))

/-- `(a, neg)` of the main accurate path from the words of `X` and `T`. -/
def lpAW (D : L64AccData) (wX wT : ℕ) : ℕ × Bool :=
  let r := l64AccRed wX
  lpW64 (r.2.2 * D.Rn.getD r.2.1 0) (lpTq (D.Rn.getD r.2.1 0) r.1 wT) (decide (wT / 2 ^ 63 = 1))

/-- **The main accurate path**, `|x| ≥ 2^-8`: the word of `RN(log2(1 + x))`. -/
def lpAccM (D : L64AccData) (wX wT : ℕ) : ℕ :=
  let r := l64AccRed wX
  let S := lpS D r.1 r.2.1 (lpAW D wX wT)
  l64Out S.1 S.2

/-- `⌊|x|·2^128⌋` from `mx = 2^52 + m` and the exponent field `E ≥ 1`. -/
def lpA (mx E : ℕ) : ℕ := if 947 ≤ E then mx * 2 ^ (E - 947) else mx / 2 ^ (947 - E)

/-- The word for a subnormal `x`, from its fraction `m` and sign bit `s`. -/
def lpSub (C1 m s : ℕ) : ℕ := (m * (2 * C1 - 3) + 2 ^ 127) / 2 ^ 128 + s * 2 ^ 63

/-- **The small accurate path**, `|x| < 2^-8`: the word of `RN(log2(1 + x))` from the word `w`. -/
def lpAccS (C : List ℕ) (w : ℕ) : ℕ :=
  if w / 2 ^ 52 % 2048 = 0 then lpSub (C.getD 0 0) (w % 2 ^ 52) (w / 2 ^ 63)
  else
    let mx := 2 ^ 52 + w % 2 ^ 52
    let E := w / 2 ^ 52 % 2048
    let s := decide (w / 2 ^ 63 = 1)
    Mathri.F64.c64Bits (2 * (mx * l64Hor s (lpA mx E) C)) s + E * 2 ^ 52 - 979 * 2 ^ 52

end Mathri.Log2p1
