/-
The accurate path of the correctly rounded binary64 `atan`, `asin` and `acos`, as a model on
natural numbers, in fixed point `F = 2^190`. Every product is truncated (a floor), and every
subtraction is of a smaller number.

The input is the word `w` of `x`, with `a = |x| = M·2^(e - 1075)` (`e` the biased exponent, `M` the
significand with its hidden bit), in the path's domain: `2^-27 ≤ a < 2^54` for `atan`,
`2^-26 ≤ a < 1` for `asin`, `2^-55 ≤ a < 1` for `acos`. Each function computes
`θ ≈ arctan(Y/X)·F` for `0 < Y ≤ X`, `F ≤ X < 2F`:

    atan, a ≤ 1:     (X, Y) = (F, a·F)                          V = θ
    atan, a > 1:     (X, Y) = (M·2^138, 2^(1213-e))             V = PI2 - θ        (X/F = a/2^E)
    asin, acos:      A = a·F,  S ≈ √(F² - A²) ≈ √(1 - a²)·F
                     a < 1/√2: (X, Y) = (2S, 2A),  otherwise (2A, 2S)
                     asin:  V = θ or PI2 - θ
                     acos:  x ≥ 0: V = PI2 - θ or θ;   x < 0: V = PI2 + θ or 2·PI2 - θ

and the result is `±RN(V/F)` (the sign of `x` for `atan` and `asin`, `+` for `acos`).

`S`: `W = F² - A²` (exact), `k` with `F²/4 ≤ W·4^k < F²`, `wt = W·4^k/F` (`z = wt/F ∈ [1/4, 1)`),
four Newton steps `y ← y·(3F - wt·(y·y/F)/F)/2^191` on `y ≈ F/√z` from the seed `SD`, and
`S = wt·y/F/2^k`.

`θ`: `j = (Y/2^180)·Q[X/2^180 mod 1024]/2^17` (`0 ≤ 128·Y/X - j < 1.27`), the exact rotation
`X1 = 128·X + j·Y`, `Y1 = 128·Y - j·X` (`arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)`), the
reciprocal `R ≈ 2^380/D` of `D = X1/2^9` by four Newton steps `R ← R·(2F - D·R/F)/F` from the
seed `RD`, `r = Y1·R/2^199 ≈ (Y1/X1)·F`, and the series of `arctan r` to `r^21` by Horner in
`u = r·r/F` (`h = c₁ - u·(c₃ - u·(…))/F`), `θ = T[j] + r·h/F`.
-/
module

public import Mathri.Sin.F64.CR.AccOut

@[expose] public section

namespace Mathri.Atan

/-- The data of the accurate path: the seeds `SD ≈ 2^12/√z`, `RD ≈ 2^12/z` (on `z ∈ [i/1024,
(i+1)/1024)`, 1024 entries), `Q[t] = ⌊2^24/(t + 1025)⌋` (1024), `T[j] ≈ arctan(j/128)·F` (256),
the coefficients `C = [c₁, c₃, …, c₂₁]`, `c_k ≈ F/k`, and `PI2 ≈ (π/2)·F`. -/
structure ArcAccData where
  SD : List ℕ
  RD : List ℕ
  Q : List ℕ
  T : List ℕ
  C : List ℕ
  PI2 : ℕ

/-- `F = 2^190`. -/
abbrev aF : ℕ := 2 ^ 190

/-! ## The square root -/

/-- A Newton step of `1/√z`, `z = wt/F`: `y ← y·(3 - z·y²)/2`. -/
def arcRsqStep (wt y : ℕ) : ℕ := y * (3 * aF - wt * (y * y / aF) / aF) / 2 ^ 191

/-- `k` with `F²/4 ≤ W·4^k < F²`, for `0 < W < F²`. -/
def arcSqK (W : ℕ) : ℕ := (379 - W.log2) / 2

/-- `S ≈ √(F² - A²)`. -/
def arcSqrt (D : ArcAccData) (A : ℕ) : ℕ :=
  let W := aF * aF - A * A
  let k := arcSqK W
  let wt := W * 4 ^ k / aF
  let y := (arcRsqStep wt)^[4] (D.SD.getD (wt / 2 ^ 180 % 1024) 0 * 2 ^ 178)
  wt * y / aF / 2 ^ k

/-! ## The arctangent -/

/-- A Newton step of `1/D`: `R ← R·(2 - D·R)`. -/
def arcRecStep (Dd R : ℕ) : ℕ := R * (2 * aF - Dd * R / aF) / aF

/-- Horner in `u`: `c₁ - u·(c₃ - u·(…))/F`, every product truncated. -/
def arcHor (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs => c - u * arcHor u (c' :: cs) / aF

/-- The index `j ≤ 128·Y/X` of the rotation. -/
def arcJ (D : ArcAccData) (X Y : ℕ) : ℕ := Y / 2 ^ 180 * D.Q.getD (X / 2 ^ 180 % 1024) 0 / 2 ^ 17

/-- `θ ≈ arctan(Y/X)·F`. -/
def arcTheta (D : ArcAccData) (X Y : ℕ) : ℕ :=
  let j := arcJ D X Y
  let X1 := X * 128 + j * Y
  let Y1 := Y * 128 - j * X
  let Dd := X1 / 2 ^ 9
  let R := (arcRecStep Dd)^[4] (D.RD.getD (Dd / 2 ^ 180 % 1024) 0 * 2 ^ 178)
  let r := Y1 * R / 2 ^ 199
  D.T.getD j 0 + r * arcHor (r * r / aF) D.C / aF

/-! ## The output -/

/-- The word of `±RN(V/F)` (`s` the sign), for `2^134 ≤ V < 2^192`. -/
def arcOut (V : ℕ) (s : Bool) : ℕ :=
  if 2 * aF ≤ V then Mathri.F64.c64Bits (V * 2 ^ 33) s + 2 ^ 52
  else Mathri.F64.c64Bits (V * 2 ^ 34) s

/-! ## The functions on the word `w` of `x` -/

/-- The sign of `x`. -/
abbrev arcS (w : ℕ) : Bool := decide (2 ^ 63 ≤ w)

/-- The biased exponent of `|x|`. -/
abbrev arcE (w : ℕ) : ℕ := w % 2 ^ 63 / 2 ^ 52

/-- The significand of `|x|`, hidden bit included. -/
abbrev arcM (w : ℕ) : ℕ := 2 ^ 52 + w % 2 ^ 52

/-- `|x|·F` (exact for `|x| ≥ 2^-107`). -/
abbrev arcA (w : ℕ) : ℕ := arcM w * 2 ^ (arcE w - 885)

/-- The word of `1/√2` rounded up: `|x| < 1/√2` iff `w % 2^63` is below it. -/
abbrev wISq2N : ℕ := 0x3fe6a09e667f3bcd

/-- **`atan`**: the word of `RN(atan x)`. -/
def atanAcc (D : ArcAccData) (w : ℕ) : ℕ :=
  if w % 2 ^ 63 ≤ 0x3ff0000000000000 then arcOut (arcTheta D aF (arcA w)) (arcS w)
  else arcOut (D.PI2 - arcTheta D (arcM w * 2 ^ 138) (2 ^ (1213 - arcE w))) (arcS w)

/-- `θ` of `asin` and `acos`. -/
def arcSinTheta (D : ArcAccData) (w : ℕ) : ℕ :=
  if w % 2 ^ 63 < wISq2N then arcTheta D (2 * arcSqrt D (arcA w)) (2 * arcA w)
  else arcTheta D (2 * arcA w) (2 * arcSqrt D (arcA w))

/-- **`asin`**: the word of `RN(asin x)`. -/
def asinAcc (D : ArcAccData) (w : ℕ) : ℕ :=
  if w % 2 ^ 63 < wISq2N then arcOut (arcSinTheta D w) (arcS w)
  else arcOut (D.PI2 - arcSinTheta D w) (arcS w)

/-- **`acos`**: the word of `RN(acos x)`. -/
def acosAcc (D : ArcAccData) (w : ℕ) : ℕ :=
  if arcS w then
    if w % 2 ^ 63 < wISq2N then arcOut (D.PI2 + arcSinTheta D w) false
    else arcOut (2 * D.PI2 - arcSinTheta D w) false
  else
    if w % 2 ^ 63 < wISq2N then arcOut (D.PI2 - arcSinTheta D w) false
    else arcOut (arcSinTheta D w) false

end Mathri.Atan
