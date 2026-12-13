/-
The accurate path of the correctly rounded binary64 `pow`, as a model on natural numbers.

Its inputs are the word `W` of `x'`, the positive normal binary64 that the `log2` reduction runs
on (`x` itself, or a subnormal `x` scaled by `2^52`, with the sign bit set: `Mathri.Log2.l64AccW`),
and `y` as two words: `Y < 2^64` and `E`, with `y = ±Y·2^(E mod 2048 - 1075)`, `2^-70 ≤ |y| < 2^64`
(from the word of a normal `y`, or from `pown`'s `n`).

**The logarithm**, in fixed point `2^320`, on the reduction of the binary64 `log2`
(`Mathri.Log2.l64AccRed`, `Mathri.Log2.l64W`): `x = 2^k·z`, `w = z·R[j] - 1`, `a = |w|·2^128`,
`neg = (w < 0)`, and

    q = c₁ ∓ a·(c₂ ∓ a·(… ∓ a·c₃₄))                    cⱼ ≈ 2^288/(j·log 2), products truncated
    M = ⌊a·q/2^96⌋ ≈ |log2(1 + w)|·2^320
    S1 = (k + 2048)·2^320 + Λ[j] (+ M for w ≥ 0),  S2 = 2049·2^320 (+ M for w < 0)

with `Λ[j] ≈ (1 - log2 R[j])·2^320`, so that `log2 x ≈ (S1 - S2)/2^320`. At the interval of `1`
(`R = 1`, `Λ = 2^320`) and `k = 0`, `S1 - S2 = ±M` is relative to `log2 x`.

**The exponent**: with `|y| = Y·2^(e - 1075)` (for `pow`, `Y` the significand and `e` the exponent
field; for `pown`, `Y = |n|` and `e = 1075`) and `S = |S1 - S2|`, `T = ⌊Y·S/2^(1139 - e)⌋ ≈
|y·log2 x|·2^256`, and `Toff = 2048·2^256 ± T` with the sign of `y·log2 x`. Then `Toff = (ie + 2048)·2^256 + f·2^256`, `0 ≤ f < 1`.

**The exponential**, in fixed point `2^256`: `f = i0/64 + i1/4096 + v`, `v < 2^-12`, and

    p = v·(E₁ + v·(E₂ + … + v·E₁₇))                   Eⱼ ≈ (log 2)^j/j!·2^256: p ≈ (2^v - 1)·2^256
    R1 = A0[i0] + A1[i1] + A0[i0]·A1[i1]/2^256         A0[i] = ⌊(2^(i/64) - 1)·2^256⌋, A1 likewise /4096
    R = R1 + p + R1·p/2^256                            2^256 + R ≈ 2^f·2^256

with every product truncated (`paMul`); every step of the exponential is from below.

**The output** rounds `N = 2^256 + R` at the bit `2^(203 + a)`, `a = max(0, -1022 - ie)`, which is
bit 52 of the significand or the subnormal grid:

    Jp = ⌊(N + 64)/2^(203 + a)⌋,  Jm = ⌊(N - 64)/2^(203 + a)⌋
    Jp ≠ Jm and Jp odd: a midpoint lies within 64 units of N: undecided (`paUnd`)
    otherwise: the word (Jp + 1)/2 + max(0, ie + 1022)·2^52

and `+∞` for `ie ≥ 1024`, `+0` for `ie < -1076`.
-/
module

public import Mathri.Log2.F64.CR.Acc

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2

/-- The data of the accurate path: `Rn` (those of `log2`, 128 entries), the coefficients `C` of the
logarithm (34), `Lam` (128), the tables `A0` and `A1` (64 each), the coefficients `E` of the
exponential (17). -/
structure PAccData where
  Rn : List ℕ
  C : List ℕ
  Lam : List ℕ
  A0 : List ℕ
  A1 : List ℕ
  E : List ℕ

/-- The fixed-point product at `2^256`, truncated. -/
def paMul (a b : ℕ) : ℕ := a * b / 2 ^ 256

/-- Horner in `v`: `c₁ + v·(c₂ + v·(… + v·cₙ))`, every product truncated. -/
def paHor (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: cs => c + paMul v (paHor v cs)

/-- `S1` and `S2`, with `log2 x ≈ (S1 - S2)/2^320`. -/
def paLog (D : PAccData) (W : ℕ) : ℕ × ℕ :=
  let r := l64AccRed W
  let aw := l64W (r.2.2 * D.Rn.getD r.2.1 0)
  let M := aw.1 * l64Hor aw.2 aw.1 D.C / 2 ^ 96
  (r.1 * 2 ^ 320 + D.Lam.getD r.2.1 0 + (if aw.2 then 0 else M),
    2049 * 2 ^ 320 + (if aw.2 then M else 0))

/-- `|y·log2 x|·2^256` from `S1`, `S2`, and `Y`, `E` with `y = ±Y·2^(E mod 2048 - 1075)`, the sign
`E/2048 mod 2` (`paYw`, `paEw` from the word of `y`; `|n|` and `1075`, the sign of `n` at `2048`, for
`pown`). -/
def paTAbs (S1 S2 Y E : ℕ) : ℕ :=
  Y * (if S1 < S2 then S2 - S1 else S1 - S2) / 2 ^ (1139 - E % 2048)

/-- The sign of `y·log2 x`. -/
def paTNeg (S1 S2 E : ℕ) : Bool := decide (S1 < S2) != decide (E / 2048 % 2 = 1)

/-- `Toff ≈ (y·log2 x + 2048)·2^256` from `S1`, `S2`, `Y` and `E`. -/
def paToff (S1 S2 Y E : ℕ) : ℕ :=
  if paTNeg S1 S2 E then 2048 * 2 ^ 256 - paTAbs S1 S2 Y E else 2048 * 2 ^ 256 + paTAbs S1 S2 Y E

/-- `Toff ≈ (y·log2 x + 2048)·2^256`. -/
def paT (D : PAccData) (W Y E : ℕ) : ℕ := paToff (paLog D W).1 (paLog D W).2 Y E

/-- `Y` from the word `wy` of a normal `y`: its significand. -/
def paYw (wy : ℕ) : ℕ := 2 ^ 52 + wy % 2 ^ 52

/-- `E` from the word `wy` of `y`: its sign and exponent field. -/
def paEw (wy : ℕ) : ℕ := wy / 2 ^ 52

/-- `R`, with `2^256 + R ≈ 2^f·2^256`, `f = (Toff mod 2^256)/2^256`. -/
def paExp (D : PAccData) (Toff : ℕ) : ℕ :=
  let f := Toff % 2 ^ 256
  let v := f % 2 ^ 244
  let t0 := D.A0.getD (f / 2 ^ 250) 0
  let t1 := D.A1.getD (f / 2 ^ 244 % 64) 0
  let p := paMul v (paHor v D.E)
  let R1 := t0 + t1 + paMul t0 t1
  R1 + p + paMul R1 p

/-- The word that the accurate path returns when it cannot decide. -/
def paUnd : ℕ := 2 ^ 64 - 1

/-- The half-width, in units of `2^-256`, of the interval around `N` tested for a midpoint. -/
def paEU : ℕ := 64

/-- The subnormal shift `a = max(0, -1022 - ie)` from `ie' = ie + 2048`. -/
def paSh (ie' : ℕ) : ℕ := if 1026 ≤ ie' then 0 else 1026 - ie'

/-- The output word from `R` and `ie' = ie + 2048`, or `paUnd`. -/
def paOut (R ie' : ℕ) : ℕ :=
  if 3072 ≤ ie' then 0x7ff0000000000000
  else if ie' < 972 then 0
  else
    let Jp := (2 ^ 256 + R + paEU) / 2 ^ 203 / 2 ^ paSh ie'
    let Jm := (2 ^ 256 + R - paEU) / 2 ^ 203 / 2 ^ paSh ie'
    if Jp ≠ Jm ∧ Jp % 2 = 1 then paUnd
    else (Jp + 1) / 2 + (if 1026 ≤ ie' then ie' - 1026 else 0) * 2 ^ 52

/-- **The accurate path** on `Y`, `E`: the word of `RN(x^y)`, or `paUnd`. -/
def paAccYE (D : PAccData) (W Y E : ℕ) : ℕ :=
  let Toff := paT D W Y E
  paOut (paExp D Toff) (Toff / 2 ^ 256)

/-- **The accurate path** on the word `wy` of `y`. -/
def paAcc (D : PAccData) (W wy : ℕ) : ℕ := paAccYE D W (paYw wy) (paEw wy)

end Mathri.Pow
