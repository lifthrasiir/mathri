/-
The accurate path of the correctly rounded binary64 `erfc` above `7/16`, as a model on natural
numbers (`ecuN`). On the word `w` of `x`, `7/16 ≤ x < 27.25`, `M` the significand (hidden bit
included) and `E` the biased exponent:

    M' = M·2^(E - 1021),  x² = M'²·2^-108 exactly
    Y = 2^139 - 2 - ⌊M'²·I/2^128⌋,  I ≈ 2^148/log 2         Y ≈ (2048 - x²/log 2)·2^128, from below
    (R, J) = Mathri.Exp2.a64KerY Y                           (2^128 + R)·2^(J - 2176) ≈ e^(-x²)
    i = ⌊w/2^48⌋ - 16348,  Zt = (w mod 2^48)·2^16             the cell, 16 a binade
    Q = eaHor Zt A_i ≈ erfcx(x)·2^S                          S = 127 below 2, E - 896 from 2
    T = Q·(2^128 + R) ≈ erfc(x)·2^(2176 + S - J),  2^253 ≤ T < 2^256
    q: T·2^q ∈ [2^255, 2^256),  G = ⌊T·2^q/2^138⌋ = ⌊⌊T/2^128⌋·2^q/2^10⌋,  t = ⌊G/2^64⌋, g = G mod 2^64
    a = (899 + S + q) - J (truncated), the subnormal shift;  Eb - 1 = J - (899 + S + q) (truncated)
    n = ⌊t/2^a⌋ + (Eb - 1)·2^53, the cell of the 54-bit grid (`Mathri.F64.g54`) that holds erfc x
    decided when G mod 2^(64 + a) is neither 0 nor 2^(64 + a) - 1; else `2^64 - 1`

The cells (`XACell`): `x = 2^(E-1023)·(j/16 + v)`, `v = Zt/2^68 ∈ [0, 1/16)`; their check
(`XACell.ok`) is `Mathri.Real.erfcxChk` on the polynomial in `h = x - c` around the cell's centre
`c`, at `32/2^S`; Horner's scheme is erf_cr's (`Mathri.Erf.eaHor`, `Mathri.Erf.hS`).
-/
module

public import Mathri.Erf.F64.CR.AccPoly
public import Mathri.Real.ErfcxChk
public import Mathri.Exp2.F64.CR.Acc

@[expose] public section

namespace Mathri.Erfc

open Mathri.Real Mathri.Erf Mathri.Exp2

/-! ## Polynomials in a dilated variable -/

/-- `pv (pdil p s) h = pv p (s·h)`. -/
def pdil : List ℚ → ℚ → List ℚ
  | [], _ => []
  | a :: as, s => a :: (pdil as s).map (s * ·)

theorem pv_pdil : ∀ (p : List ℚ) (s : ℚ) (h : ℝ), pv (pdil p s) h = pv p (s * h)
  | [], _, _ => rfl
  | a :: as, s, h => by
    have e : ∀ q : List ℚ, pv (q.map (s * ·)) h = s * pv q h := fun q => pv_psmul s q h
    simp only [pdil, pv_cons, e, pv_pdil as s h]; ring

/-! ## The cells -/

/-- A cell: the binade `E`, `j = ⌊16·x/2^(E-1023)⌋`, the coefficients `A_k` and the parameters
`n` (precision) and `N` (degree) of the check. -/
structure XACell where
  E : ℕ
  j : ℕ
  A : List ℤ
  n : ℕ
  N : ℕ

namespace XACell

def dflt : XACell := ⟨0, 0, [], 1, 1⟩

/-- The scale: `Q ≈ erfcx(x)·2^S`. -/
def S (e : XACell) : ℕ := if e.E ≤ 1023 then 127 else e.E - 896

/-- `2^(E - 1023)`. -/
def b (e : XACell) : ℚ := 2 ^ e.E / 2 ^ 1023

/-- The centre and the radius of the cell. -/
def c (e : XACell) : ℚ := e.b * (2 * e.j + 1) / 32
def r (e : XACell) : ℚ := e.b / 32

/-- The polynomial in `h = x - c`: `v = 1/32 + h/b`. -/
def P (e : XACell) : List ℚ := pdil (pshift (e.A.map fun a : ℤ => (a : ℚ) / 2 ^ e.S) (1 / 32)) (1 / e.b)

/-- The bound of the check. -/
def chk (e : XACell) : ℚ := erfcxChk e.c e.r e.P e.n e.N e.n 1

/-- The checks of a cell: `erfcxChk` at `32/2^S`, Horner's bounds, and `Q ≥ 2^125`. -/
def ok (e : XACell) : Bool :=
  decide (0 < e.N) && decide (16 ≤ e.j) && decide (e.chk ≤ 32 / 2 ^ e.S) && horOK e.A &&
    decide (2 ^ 125 + hB e.A.tail / 16 + 2 ≤ e.A.headD 0)

end XACell

/-- The layout of the cells: `96` of them, the cell `i` at `16E + j = i + 16364`, `16 ≤ j < 32`,
`25` coefficients each. -/
def XALayout (cells : List XACell) : Bool :=
  cells.length == 96 && (List.range 96).all fun i =>
    let e := cells.getD i XACell.dflt
    decide (16 * e.E + e.j = i + 16364) && decide (16 ≤ e.j) && decide (e.j < 32) && decide (e.A.length = 25)

/-- Every cell is checked and in place. -/
def XACellsOK (cells : List XACell) : Prop :=
  XALayout cells = true ∧ ∀ i < 96, (cells.getD i XACell.dflt).ok = true

theorem xaCellsOK_of {cells : List XACell} (hL : XALayout cells = true)
    (h : ∀ i < 96, (cells.getD i XACell.dflt).ok = true) : XACellsOK cells := ⟨hL, h⟩

/-! ## The model -/

/-- The biased exponent and `M' = M·2^(E - 1021)`. -/
def ecE (w : ℕ) : ℕ := w / 2 ^ 52 % 2048
def ecM (w : ℕ) : ℕ := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (ecE w - 1021)

/-- `Y ≈ (2048 - x²/log 2)·2^128`, from below. -/
def ecY (I w : ℕ) : ℕ := 2 ^ 139 - 2 - ecM w * ecM w * I / 2 ^ 128

/-- The cell index, `Zt`, and the scale. -/
def ecI (w : ℕ) : ℕ := w / 2 ^ 48 - 16348
def ecZ (w : ℕ) : ℕ := w % 2 ^ 48 * 2 ^ 16
def ecS (w : ℕ) : ℕ := if ecE w ≤ 1023 then 127 else ecE w - 896

/-- `Q ≈ erfcx(x)·2^S`. -/
def ecQ (cells : List XACell) (w : ℕ) : ℕ :=
  eaHor (ecZ w) ((cells.getD (ecI w) XACell.dflt).A.map fun a : ℤ => (a % 2 ^ 128).toNat)

/-- `T = Q·(2^128 + R)`. -/
def ecT (D : A64Data) (I : ℕ) (cells : List XACell) (w : ℕ) : ℕ :=
  ecQ cells w * (2 ^ 128 + (a64KerY D (ecY I w)).1)

/-- The doublings `q` from the top word of `⌊T/2^128⌋`. -/
def ecq (Th : ℕ) : ℕ := (if Th / 2 ^ 64 < 2 ^ 63 then 1 else 0) + (if Th / 2 ^ 64 < 2 ^ 62 then 1 else 0)

/-- The decision and the cell from `G`, the shift `a` and `Eb - 1`. -/
def ecOut (G a eb : ℕ) : ℕ :=
  if (G % 2 ^ 64 ≠ 0 ∨ G / 2 ^ 64 % 2 ^ a ≠ 0) ∧
      (G % 2 ^ 64 ≠ 2 ^ 64 - 1 ∨ G / 2 ^ 64 % 2 ^ a ≠ 2 ^ a - 1)
  then G / 2 ^ 64 / 2 ^ a + eb * 2 ^ 53 else 2 ^ 64 - 1

/-- **The accurate path above `7/16`**: the cell of `erfc x`, or `2^64 - 1`. -/
def ecuN (D : A64Data) (I : ℕ) (cells : List XACell) (w : ℕ) : ℕ :=
  let Th := ecT D I cells w / 2 ^ 128
  let q := ecq Th
  let J := ecY I w / 2 ^ 128
  ecOut (Th * 2 ^ q / 2 ^ 10) ((899 + ecS w + q) - J) (J - (899 + ecS w + q))

end Mathri.Erfc
