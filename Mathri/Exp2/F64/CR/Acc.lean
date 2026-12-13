/-
The accurate path of the correctly rounded binary64 `exp2`, as a model on natural numbers.

From the word `w` of `x` (finite, `-1075 < x < 1024`, `|x| ≥ 2^-56`, so `x` is normal):

    m = 2^52 + (w mod 2^52), E = the exponent field        |x| = m·2^(E - 1075)
    Y = 2^139 ± m·2^(E - 947)                              Y = (x + 2048)·2^128 exactly
    U = Y mod 2^122, i0 = ⌊Y/2^122⌋ mod 64, ie' = ⌊Y/2^128⌋  x = ie' - 2048 + i0/64 + U/2^128
    p = U·H/2^128,  H = K₁ + U·(K₂ + U·(… + U·K₁₃))       p/2^128 ≈ 2^u - 1, u = U/2^128 < 2^-6
    R = t + p + t·p/2^128,  t = A[i0]                       (2^128 + R)/2^128 ≈ 2^(x - ie)

with every product truncated (`a64Mul`), `A[i] = ⌊(2^(i/64) - 1)·2^128⌋` and `Kⱼ` within one unit of
`(log 2)^j/j!·2^128`: every approximation is from below, and `R < 2^128`. With `ie = ie' - 2048`,
the word of the result is

    J = 2^53 + ⌊R/2^75⌋                                     the top 54 bits of 2^128 + R
    a = max(0, -1022 - ie),  Q = ⌊(⌊J/2^a⌋ + 1)/2⌋            rounded half up at the right bit
    word = Q + max(0, ie + 1022)·2^52

`Q` is `2^128 + R` rounded to 53 bits (normal results) or to the subnormal grid; half up is
nearest, since under the TMD axiom no result is near a midpoint.
-/
module

public import Mathri.Exp2.F64.CR.TMD

@[expose] public section

namespace Mathri.Exp2

/-- The data of the accurate path: the table `A` (64 entries) and the coefficients `K` (13). -/
structure A64Data where
  A : List ℕ
  K : List ℕ

/-- The fixed-point product, truncated: `a·b/2^128`. -/
def a64Mul (a b : ℕ) : ℕ := a * b / 2 ^ 128

/-- Horner in `U`: `c₁ + U·(c₂ + U·(… + U·cₙ))`, every product truncated. -/
def a64Hor (U : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: cs => c + a64Mul U (a64Hor U cs)

/-- `(x + 2048)·2^128` from the word of `x`. -/
def a64Red (w : ℕ) : ℕ :=
  let X := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 947)
  if w / 2 ^ 63 % 2 = 1 then 2 ^ 139 - X else 2 ^ 139 + X

/-- `2^128 + R ≈ 2^f·2^128`, `f = (Y mod 2^128)/2^128`, and `⌊Y/2^128⌋`, for any `Y`. -/
def a64KerY (D : A64Data) (Y : ℕ) : ℕ × ℕ :=
  let U := Y % 2 ^ 122
  let t := D.A.getD (Y / 2 ^ 122 % 64) 0
  let p := a64Mul U (a64Hor U D.K)
  (t + p + a64Mul t p, Y / 2 ^ 128)

/-- `2^128 + R ≈ 2^(x - ie)·2^128`, and `ie + 2048`. -/
def a64Ker (D : A64Data) (w : ℕ) : ℕ × ℕ := a64KerY D (a64Red w)

/-- The output word from `R` and `ie' = ie + 2048`. -/
def a64Out (R ie' : ℕ) : ℕ :=
  let J := 2 ^ 53 + R / 2 ^ 75
  let a := if 1026 ≤ ie' then 0 else 1026 - ie'
  let E := if 1026 ≤ ie' then ie' - 1026 else 0
  (J / 2 ^ a + 1) / 2 + E * 2 ^ 52

/-- The output word from any `Y ≈ (X + 2048)·2^128`: the word of `RN(2^X)` when `Y` is close enough
from below (`a64AccY_spec`). -/
def a64AccY (D : A64Data) (Y : ℕ) : ℕ :=
  a64Out (a64KerY D Y).1 (Y / 2 ^ 128)

/-- **The accurate path**: the word of `RN(2^x)` from the word `w` of `x`. -/
def a64Acc (D : A64Data) (w : ℕ) : ℕ :=
  a64AccY D (a64Red w)

end Mathri.Exp2
