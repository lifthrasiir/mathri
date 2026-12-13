/-
The accurate path of the correctly rounded binary64 `log2`, as a model on natural numbers.

Its input is the word `W` of `x'`, the normal positive binary64 the fast path ran on, with the sign
bit set when `x'` is the subnormal `x` scaled by `2^52`. The reduction is the fast path's
(`Mathri.Log2.l2_red_word`): `x' = 2^k'·z` with `z` in the `j`-th interval, `k = k' - 52·sc`, and

    Z = z·2^53,  P = Z·Rn[j] = z·R·2^96                  Rn[j] = R[j]·2^43, exact
    w = z·R - 1,  a = |w|·2^128,  neg = (w < 0)          a = |P - 2^96|·2^32, exact
    q = c₁ ∓ a·(c₂ ∓ a·(… ∓ a·c₁₆))                     every product truncated (`a64Mul`)
    M = 2·a·q ≈ |log2(1 + w)|·2^256                      cⱼ ≈ 2^127/(j·log 2)

with `-` for `w ≥ 0` (the alternating series of `log2(1 + w)`) and `+` for `w < 0` (`-log2(1 - |w|)`,
all terms of one sign). With `Λ[j] ≈ (λ + 1)·2^256`, `λ = -log2 R[j]` (`Λ = 2^256` at the interval
of `1`, where `R = 1`), `log2 x = k + λ + log2(1 + w)` is

    S1 - S2,  S1 = (k + 2048)·2^256 + Λ[j] (+ M for w ≥ 0),  S2 = 2049·2^256 (+ M for w < 0)

over `2^256`. The output takes `T = |S1 - S2|` and its sign: for `T ≥ 2^256` (`|log2 x| ≥ 1`) the
word of `RN(⌊T/2^64⌋/2^224)` (`Mathri.F64.c64Bits`) plus `32·2^52`, which is `RN(T/2^256)`; below,
the word of `RN(⌊T/2^32⌋/2^224)`; for `T = 0` (`x = 1`) the word of `+0`.
-/
module

public import Mathri.Sin.F64.CR.AccOut
public import Mathri.Exp2.F64.CR.Acc

@[expose] public section

namespace Mathri.Log2

open Mathri.Exp2

/-- The data of the accurate path: `Rn` and `Lam` (128 entries each), the coefficients `C` (16). -/
structure L64AccData where
  Rn : List ℕ
  Lam : List ℕ
  C : List ℕ

/-- Horner in `a`: `c₁ + a·(c₂ + …)` for `neg`, `c₁ - a·(c₂ - …)` otherwise, every product
truncated. -/
def l64Hor (neg : Bool) (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs =>
      if neg then c + a64Mul a (l64Hor neg a (c' :: cs)) else c - a64Mul a (l64Hor neg a (c' :: cs))

/-- The reduction from the word `W`: `k + 2048`, the index `j` and `Z = z·2^53`. -/
def l64AccRed (W : ℕ) : ℕ × ℕ × ℕ :=
  let ix := W % 2 ^ 63
  let u := ix + 7201068154180949
  let kk := u / 2 ^ 52
  let zw := ix + 2 ^ 62 - kk * 2 ^ 52
  (kk + 1024 - 52 * (W / 2 ^ 63), u / 2 ^ 45 % 128,
    (2 ^ 52 + zw % 2 ^ 52) * (if zw / 2 ^ 52 % 2 = 1 then 2 else 1))

/-- `|w|·2^128` and the sign of `w`, from `P = z·R·2^96`. -/
def l64W (P : ℕ) : ℕ × Bool :=
  if P < 2 ^ 96 then ((2 ^ 96 - P) * 2 ^ 32, true) else ((P - 2 ^ 96) * 2 ^ 32, false)

/-- `S1` and `S2`, with `log2 x ≈ (S1 - S2)/2^256`. -/
def l64AccKer (D : L64AccData) (W : ℕ) : ℕ × ℕ :=
  let r := l64AccRed W
  let aw := l64W (r.2.2 * D.Rn.getD r.2.1 0)
  let M := 2 * (aw.1 * l64Hor aw.2 aw.1 D.C)
  (r.1 * 2 ^ 256 + D.Lam.getD r.2.1 0 + (if aw.2 then 0 else M),
    2049 * 2 ^ 256 + (if aw.2 then M else 0))

/-- The output word from `T ≈ |y|·2^256` and the sign `s` of `y`. -/
def l64OutT (T : ℕ) (s : Bool) : ℕ :=
  if T = 0 then 0
  else if 2 ^ 256 ≤ T then Mathri.F64.c64Bits (T / 2 ^ 64) s + 32 * 2 ^ 52
  else Mathri.F64.c64Bits (T / 2 ^ 32) s

/-- The output word from `S1` and `S2`. -/
def l64Out (S1 S2 : ℕ) : ℕ :=
  l64OutT (if S1 < S2 then S2 - S1 else S1 - S2) (decide (S1 < S2))

/-- **The accurate path**: the word of `RN(log2 x)` from the word `W`. -/
def l64Acc (D : L64AccData) (W : ℕ) : ℕ :=
  l64Out (l64AccKer D W).1 (l64AccKer D W).2

end Mathri.Log2
