/-
The accurate path of the correctly rounded binary64 `erf`, as a model on natural numbers: from the
word `w` of `x`, `0 < |x| < 95/16`, the index `n` of the cell of the 54-bit grid
(`Mathri.F64.g54`) that holds `|erf x|`, or `0` when the path cannot decide it. On `a = |x|`,
`M` its significand (hidden bit included), `E` its biased exponent and `K = max(E, 1)`:

    a < 1/16:   A = ⌊a·2^128⌋,  U = ⌊A²/2^128⌋,  T = C₀ - U·(C₁ - U·(…)/2^128)/2^128   (`l64Hor`)
                T ≈ erf(a)/a·2^127,  C_k ≈ 2/√π/(k!·(2k + 1))·2^127
                V = M·T ≈ erf(a)·2^(1202 - K),  s = 126 or 127 (V ≥ 2^180),  n = (K - 1 + j)·2^53 + ⌊V/2^s⌋
                decided when V mod 2^s is more than 4M from both ends
    a ≥ 1/16:   i = ⌊16a⌋,  Zt = (16a - i)·2^64,  v = a - i/16 = Zt/2^68
                Y = A₀ + ⌊v·(A₁ + ⌊v·(…)⌋)⌋ ≈ erf(a)·2^126, in two's complement modulo 2^128 (`eaHor`)
                s = 69 + q (2^(122+q+1) ≤ Y …),  n = (1018 + q)·2^53 + ⌊Y/2^s⌋
                decided when Y mod 2^s is more than 3 from both ends

The coefficients `A_k` of each cell are signed (`ℤ`), stored modulo `2^128`; Horner's scheme on
them is exact up to the floors, provided every partial sum stays below `2^127` in magnitude
(`Mathri.Erf.ACell64.ok`).
-/
module

public import Mathri.Log2.F64.CR.Acc

@[expose] public section

namespace Mathri.Erf

/-- The data of the accurate path: the coefficients `A_k` of the cells `i = 0 … 94` (row `0`
unused), and the small path's `C_k`. -/
structure EA64Data where
  A : List (List ℤ)
  C : List ℕ

/-- The biased exponent of `|x|`. -/
def eaE (w : ℕ) : ℕ := w % 2 ^ 63 / 2 ^ 52

/-- The significand of `|x|`, the hidden bit included. -/
def eaM (w : ℕ) : ℕ := w % 2 ^ 52 + if eaE w = 0 then 0 else 2 ^ 52

/-- `K = max(E, 1)`: `|x| = M·2^(K - 1075)`. -/
def eaK (w : ℕ) : ℕ := if eaE w = 0 then 1 else eaE w

/-- Whether `V mod 2^s` is more than `e` from both ends of `[0, 2^s)`. -/
def eaDec (V s e : ℕ) : Bool := decide (e < V % 2 ^ s) && decide (V % 2 ^ s + e < 2 ^ s)

/-! ## The small path -/

/-- `⌊|x|·2^128⌋` for `|x| < 1/16`, `0` below `2^-128`. -/
def eaA (M E : ℕ) : ℕ := if E < 819 then 0 else M * 2 ^ (E - 819) / 2 ^ 128

/-- `V = M·T`. -/
def eaV (C : List ℕ) (w : ℕ) : ℕ :=
  let A := eaA (eaM w) (eaE w)
  eaM w * Mathri.Log2.l64Hor false (A * A / 2 ^ 128) C

/-- `j = 1` when `V ≥ 2^180`. -/
def eaJ (V : ℕ) : ℕ := if 2 ^ 180 ≤ V then 1 else 0

/-- The small path. -/
def eaSmall (C : List ℕ) (w : ℕ) : ℕ :=
  let V := eaV C w
  if eaDec V (126 + eaJ V) (4 * eaM w) then (eaK w - 1 + eaJ V) * 2 ^ 53 + V / 2 ^ (126 + eaJ V)
  else 0

/-! ## The cells -/

/-- The cell `i = ⌊16|x|⌋`. -/
def eaI (w : ℕ) : ℕ := eaM w / 2 ^ (1071 - eaE w)

/-- `Zt = (16|x| - i)·2^64`. -/
def eaZ (w : ℕ) : ℕ := eaM w * 2 ^ (eaE w - 1007) % 2 ^ 64

/-- Horner's scheme modulo `2^128` on coefficients in two's complement: a partial sum `H ≥ 2^127`
stands for `H - 2^128`, and `⌊Zt·(H - 2^128)/2^68⌋ = ⌊Zt·H/2^68⌋ - Zt·2^60`. -/
def eaHor (Zt : ℕ) : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: a' :: as =>
      (a + Zt * eaHor Zt (a' :: as) / 2 ^ 68 +
        (if 2 ^ 127 ≤ eaHor Zt (a' :: as) then (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0)) % 2 ^ 128

/-- The coefficients of the cell `i` modulo `2^128`. -/
def eaCo (D : EA64Data) (i : ℕ) : List ℕ := (D.A.getD i []).map fun a => (a % 2 ^ 128).toNat

/-- `Y ≈ erf(|x|)·2^126`. -/
def eaY (D : EA64Data) (w : ℕ) : ℕ := eaHor (eaZ w) (eaCo D (eaI w))

/-- `q` with `2^(122 + q) ≤ Y < 2^(123 + q)` (for `2^122 ≤ Y < 2^126`). -/
def eaQ (Y : ℕ) : ℕ :=
  (if 2 ^ 123 ≤ Y then 1 else 0) + (if 2 ^ 124 ≤ Y then 1 else 0) + (if 2 ^ 125 ≤ Y then 1 else 0)

/-- The cell path. -/
def eaCell (D : EA64Data) (w : ℕ) : ℕ :=
  let Y := eaY D w
  if eaDec Y (69 + eaQ Y) 3 then (1018 + eaQ Y) * 2 ^ 53 + Y / 2 ^ (69 + eaQ Y) else 0

/-- `|x| < 1/16`. -/
abbrev eaIsSmall (w : ℕ) : Prop := w % 2 ^ 63 < 0x3fb0000000000000

/-- **The accurate path**: the cell of `|erf x|`, or `0`. -/
def eaN (D : EA64Data) (w : ℕ) : ℕ := if eaIsSmall w then eaSmall D.C w else eaCell D w

end Mathri.Erf
