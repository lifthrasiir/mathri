/-
The listed inputs of the axioms `Mathri.TMD.sinhf_cell`, `coshf_cell` and `tanhf_cell`, checked one
by one: `x = n·2^-48`, an enclosure `lo ≤ 2^P·e^(x)` (`e^(2x)` for `tanh`) `≤ hi` checked by
`Mathri.F32.expOK`, and the function of the enclosure strictly inside the listed cell of the 25-bit
grid, on the scale `2^200` (`g25s`). The proofs are in `Mathri.Sinh.F32.CR.CellPoly.CellOf`.
-/
module

public import Mathri.F32.ExpEnc
public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly

open Mathri.F32

/-- `2^200·g25 n`, an integer. -/
def g25s (n : ℕ) : ℕ :=
  if n < 2 ^ 24 then n * 2 ^ 50 else (2 ^ 24 + n % 2 ^ 24) * 2 ^ (n / 2 ^ 24 + 49)

/-- `a·2^-200 < (E - 1/E)/2 < b·2^-200` for every `E` with `lo ≤ 2^P·E ≤ hi`. -/
def sinhIn (P lo hi a b : ℕ) : Bool :=
  Nat.ble (2 ^ P) lo && Nat.blt (a * (2 * lo * 2 ^ P)) ((lo * lo - 2 ^ P * 2 ^ P) * 2 ^ 200) &&
    Nat.blt ((hi * hi - 2 ^ P * 2 ^ P) * 2 ^ 200) (b * (2 * hi * 2 ^ P))

/-- `a·2^-200 < (E + 1/E)/2 < b·2^-200` for every `E` with `lo ≤ 2^P·E ≤ hi`. -/
def coshIn (P lo hi a b : ℕ) : Bool :=
  Nat.ble (2 ^ P) lo && Nat.blt (a * (2 * lo * 2 ^ P)) ((lo * lo + 2 ^ P * 2 ^ P) * 2 ^ 200) &&
    Nat.blt ((hi * hi + 2 ^ P * 2 ^ P) * 2 ^ 200) (b * (2 * hi * 2 ^ P))

/-- `a·2^-200 < (E - 1)/(E + 1) < b·2^-200` for every `E` with `lo ≤ 2^P·E ≤ hi`. -/
def tanhIn (P lo hi a b : ℕ) : Bool :=
  Nat.ble (2 ^ P) lo && Nat.blt (a * (lo + 2 ^ P)) ((lo - 2 ^ P) * 2 ^ 200) &&
    Nat.blt ((hi - 2 ^ P) * 2 ^ 200) (b * (hi + 2 ^ P))

/-- A listed input: the word `w`, its cell `c`, `x = n·2^-48`, and the enclosure `lo, hi` of
`2^P·e^(x)` (`e^(2x)` for `tanh`). -/
structure NearIn where
  w : ℕ
  c : ℕ
  n : ℕ
  lo : ℕ
  hi : ℕ

/-- The precision of the enclosures. -/
def nearP : ℕ := 170

/-- The check of a listed input of `sinh` (`fn = 0`), `cosh` (`1`) or `tanh` (`2`). -/
def nearOK (fn : ℕ) (t : NearIn) : Bool :=
  decodes t.w ((t.n : ℚ) / 2 ^ 48) &&
    match fn with
    | 0 => expOK nearP false t.n 0 0 t.lo t.hi && sinhIn nearP t.lo t.hi (g25s t.c) (g25s (t.c + 1))
    | 1 => expOK nearP false t.n 0 0 t.lo t.hi && coshIn nearP t.lo t.hi (g25s t.c) (g25s (t.c + 1))
    | _ => expOK nearP false (2 * t.n) 0 0 t.lo t.hi &&
      tanhIn nearP t.lo t.hi (g25s t.c) (g25s (t.c + 1))

end Mathri.Sinh.F32.CR.CellPoly
