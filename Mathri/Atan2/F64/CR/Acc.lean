/-
The accurate path of the correctly rounded binary64 `atan2`, as a model on natural numbers in
fixed point `F = 2^254`: every product is truncated (a floor), and every subtraction is of a
smaller number.

The input is the words `wa`, `wb` of the normalized `A ≤ B` of the general case
(`Mathri.Atan2.a2Gen`: `B ∈ [1/2, 1)`, `Q = A/B ∈ [2^-57, 1]`) and the quadrant (`xpos`, `inv`).
With `M_a`, `M_b` the significands and `d = E_b - E_a`, `Q = (M_a/M_b)·2^-d`, and the path
computes `θ' ≈ arctan(Q)·2^d·F`, relatively, from

    X = M_b·2^202 ∈ [F, 2F),  Yp = M_a·2^202,  Y = Yp/2^d         Y/X = Q
    j = (Y/2^244)·Q[X/2^244 mod 1024]/2^17                       0 ≤ 128·Y/X - j < 1.27
    X1 = 128·X + j·Y,  Y1 = 128·Yp - j·X·2^d                      Y1/X1 = ρ·2^d,
                                                                  arctan Q = arctan(j/128) + arctan ρ
    R ≈ F²/D, D = X1/2^9, by five Newton steps from the seed RD
    r = Y1·R/2^263 ≈ ρ·2^d·F,  u = r·r/2^(254 + 2d) ≈ ρ²·F
    θ' = T[j]·2^d + r·h/F,  h = c₁ - u·(c₃ - u·(…))/F to c₃₅        (Horner, every product truncated)

`j ≥ 1` only for `Q ≥ 1/128`, so `d ≤ 7` there; for `j = 0`, `T[0] = 0` and `θ'` is relative to
`arctan Q` however small `Q` is. The value rounded is `θ'/2^(254+d)` in the first octant
(`x > 0`, `|y| ≤ |x|`), and otherwise `V/F` with `θ = θ'/2^d` and `V = PI2 - θ`, `PI2 + θ` or
`2·PI2 - θ`.

The output (`a2Out`) rounds `N/2^(254+e)` for `2^252 ≤ N < 2^256` to nearest from the bits of
`N` below its 53 leading ones, and fails (the word `0`) when `N` is within `2^27` of a midpoint:
the error of `N` is below `2^24`, so a run that does not fail is correctly rounded, and
`Mathri.TMD.atan2_tmd` says that none fails.
-/
module

public import Mathri.Atan.F64.CR.Acc

@[expose] public section

namespace Mathri.Atan2

/-- The data of the accurate path: the seeds `RD ≈ 2^12/z` (on `z ∈ [i/1024, (i+1)/1024)`) and
`Q[t] = ⌊2^24/(t + 1025)⌋` of the binary64 `atan` (`Mathri.Atan.ArcAccData`), `T[j] ≈
arctan(j/128)·F` (`j ≤ 128`) and `PI2 ≈ (π/2)·F`. -/
structure A2AccData where
  RD : List ℕ
  Q : List ℕ
  T : List ℕ
  PI2 : ℕ

/-- `F = 2^254`. -/
abbrev bF : ℕ := 2 ^ 254

/-- The coefficients `c_{2n+1}`, `F/(2n+1)` rounded to nearest, `n < 18`. -/
def bC : List ℕ := (List.range 18).map fun n => (2 * bF + (2 * n + 1)) / (2 * (2 * n + 1))

/-- A Newton step of `1/D`: `R ← R·(2 - D·R)`. -/
def bRecStep (Dd R : ℕ) : ℕ := R * (2 * bF - Dd * R / bF) / bF

/-- Horner in `u`: `c₁ - u·(c₃ - u·(…))/F`, every product truncated. -/
def bHor (u : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: c' :: cs => c - u * bHor u (c' :: cs) / bF

/-- The index `j ≤ 128·Y/X` of the rotation. -/
def bJ (D : A2AccData) (X Y : ℕ) : ℕ := Y / 2 ^ 244 * D.Q.getD (X / 2 ^ 244 % 1024) 0 / 2 ^ 17

/-- The reciprocal of `D = X1/2^9`: `R ≈ F²/D`. -/
def bRec (D : A2AccData) (Dd : ℕ) : ℕ :=
  (bRecStep Dd)^[5] (D.RD.getD (Dd / 2 ^ 244 % 1024) 0 * 2 ^ 242)

/-- `θ' ≈ arctan(Y/X)·2^d·F` from `X`, `Yp = Y·2^d`, `d`. -/
def bTheta (D : A2AccData) (X Yp d : ℕ) : ℕ :=
  let Y := Yp / 2 ^ d
  let j := bJ D X Y
  let X1 := X * 128 + j * Y
  let Y1 := Yp * 128 - j * (X * 2 ^ d)
  let r := Y1 * bRec D (X1 / 2 ^ 9) / 2 ^ 263
  let u := r * r / 2 ^ (254 + 2 * d)
  D.T.getD j 0 * 2 ^ d + r * bHor u bC / bF

/-! ## The output -/

/-- The error bound of `N`, in its units. -/
abbrev bErr : ℕ := 2 ^ 24

/-- The left shift that brings `N ∈ [2^252, 2^256)` to `[2^255, 2^256)`: `255 - log₂ N`. -/
def a2K (N : ℕ) : ℕ :=
  (if N < 2 ^ 255 then 1 else 0) + (if N < 2 ^ 254 then 1 else 0) + (if N < 2 ^ 253 then 1 else 0)

/-- The word of `RN(N/2^(254+e))` for `2^252 ≤ N < 2^256`, or `0` (a failure) when the bits of
`N' = N·2^k ∈ [2^255, 2^256)` below its 53 leading ones are within `2^27` of a half: then `N` is
within `2^27` of a midpoint. The word adds the exponent field `1023 - k - e` (one below the
binade's, the leading bit adding one), the 53 leading bits `K` and the round bit (bit 202 of
`N'`, which decides once `N'` is not near a half). -/
def a2Out (N e : ℕ) : ℕ :=
  let k := a2K N
  let N' := N * 2 ^ k
  if (N' + 2 ^ 202 + 2 ^ 27) % 2 ^ 203 ≤ 2 ^ 28 then 0
  else (1023 - k - e) * 2 ^ 52 + N' / 2 ^ 203 + N' / 2 ^ 202 % 2

/-! ## The function on the words -/

/-- The significand of a positive normal binary64, hidden bit included (`Mathri.Atan.arcM`). -/
abbrev a2M (w : ℕ) : ℕ := Mathri.Atan.arcM w

/-- The biased exponent (`Mathri.Atan.arcE`). -/
abbrev a2E (w : ℕ) : ℕ := Mathri.Atan.arcE w

/-- `θ'` of `A`, `B` (words `wa`, `wb`), with `d = E_b - E_a`. -/
def a2Th (D : A2AccData) (wa wb : ℕ) : ℕ :=
  bTheta D (a2M wb * 2 ^ 202) (a2M wa * 2 ^ 202) (a2E wb - a2E wa)

/-- The value rounded and its extra exponent: `θ'` with `d` in the first octant, otherwise
`V` with `0`. -/
def a2N (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) : ℕ × ℕ :=
  let d := a2E wb - a2E wa
  let th := a2Th D wa wb
  if xpos then
    if inv then (D.PI2 - th / 2 ^ d, 0) else (th, d)
  else
    if inv then (D.PI2 + th / 2 ^ d, 0) else (2 * D.PI2 - th / 2 ^ d, 0)

/-- **What the word program of the accurate path needs of the words**: `d ≤ 57`, and `θ'` and the
value rounded below `2^256`. -/
def A2AccPre (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) : Prop :=
  a2E wb - a2E wa ≤ 57 ∧ a2Th D wa wb < 2 ^ 256 ∧ (a2N D wa wb xpos inv).1 < 2 ^ 256

/-- **The accurate path**: the word of `RN(atan2)`'s magnitude, or `0` when the run fails. -/
def a2Acc (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) : ℕ :=
  let N := a2N D wa wb xpos inv
  a2Out N.1 N.2

end Mathri.Atan2
