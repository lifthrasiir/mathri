/-
The middle path of the binary64 `tgamma` (`2^-56 ≤ |x| < 8.5`), as a Lean model in round-to-nearest
(`tgMid nf x`, `nf`: no FMA):

    n = RN(x + 1.5·2^52) - 1.5·2^52,  t = x - n,  y = 32·t,  k = round(y),  z = y - k   (exact)
    (s, l) = cell k + 16 at z (`Mathri.Tgamma.DCell.eval`), ≈ Γ(1 + t);  (gh, gl) = Fast2Sum(s, l)
    n ≥ 1:  (gh, gl)·(x - 1)·…·(x - (n - 1)), then RN(h + l)
    n ≤ 0:  D = t·(x + 0)·…·(x + (-n - 1)), then RN(q1 + q2), (q1, q2) = (gh + gl)/D

with the products as `Mathri.Tgamma.ddChain` over 8 slots, a slot out of range multiplying by `1`.
-/
module

public import Mathri.Tgamma.F64.Chain
public import Mathri.Tgamma.F64.Div
public import Mathri.Tgamma.F64.Red
public import Mathri.Tgamma.F64.Data
public import Mathri.Erf.F64.Poly
public import Mathri.Erf.F32.Fn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (tailM erfTab dq)
open Mathri.Tgamma.F64.Data (cells)

/-- The coefficients' tables, from the cells, padded with zeros to 64 entries (a C table has a
power-of-two length). -/
def tgT : List (List (BitVec 64)) :=
  (List.range 14).map fun j => (cells.map fun g => BitVec.ofNat 64 (g.d.ws.getD j 0)) ++
    List.replicate 31 0#64

/-- A coefficient of the cell `i`. -/
def tgCo (j : ℕ) (i : BitVec 32) : Binary64 := f64w (erfTab (tgT.getD j []) i)

/-- The cell `i` at `z`. -/
noncomputable def tgCell (z : Binary64) (i : BitVec 32) : Binary64 × Binary64 :=
  hddM .nearest (tgCo 0 i) (tgCo 1 i) (tgCo 2 i) z
    (tailM .nearest (tgCo 3 i) z ((tgT.drop 4).map fun T => erfTab T i))

/-- The default cell. -/
def gDflt : GCell := ⟨⟨[], 0⟩, 0, 0⟩

/-- The tables hold the cells' words. -/
theorem tgT_ok : ((List.range 33).all fun i =>
    ((List.range 4).all fun j =>
      erfTab (tgT.getD j []) (BitVec.ofNat 32 i) == (cells.getD i gDflt).d.ws.getD j 0) &&
    (((tgT.drop 4).map fun T => erfTab T (BitVec.ofNat 32 i)) ==
      (cells.getD i gDflt).d.ws.drop 4)) = true := by
  decide +kernel

theorem tgCell_eq (z : Binary64) {i : ℕ} (hi : i < 33) :
    tgCell z (BitVec.ofNat 32 i) = (cells.getD i gDflt).d.eval .nearest z := by
  have h := List.all_eq_true.1 tgT_ok i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  unfold tgCell tgCo DCell.eval DCell.w
  rw [h1 0 (by norm_num), h1 1 (by norm_num), h1 2 (by norm_num), h1 3 (by norm_num), h2]

/-- The index of the cell: the low 32 bits of `RN(y + 1.5·2^52)`, plus 16. -/
def tgIdx (s2 : Binary64) : BitVec 32 := (bits64 s2).setWidth 32 + 16#32

/-- The words of the slots `k + 1`, `k < 8`: `k + 1` and `-k` (the constants `c` of `x - c`), and
the thresholds `k + 3/2` (on `n > k + 3/2`) and `-1/2 - k` (on `n < -1/2 - k`). -/
def facPC : List ℕ := [0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000,
  0x4010000000000000, 0x4014000000000000, 0x4018000000000000, 0x401c000000000000, 0x4020000000000000]
def facNC : List ℕ := [0x0000000000000000, 0xbff0000000000000, 0xc000000000000000,
  0xc008000000000000, 0xc010000000000000, 0xc014000000000000, 0xc018000000000000, 0xc01c000000000000]
def facPA : List ℕ := [0x3ff8000000000000, 0x4004000000000000, 0x400c000000000000,
  0x4012000000000000, 0x4016000000000000, 0x401a000000000000, 0x401e000000000000, 0x4021000000000000]
def facNA : List ℕ := [0xbfe0000000000000, 0xbff8000000000000, 0xc004000000000000,
  0xc00c000000000000, 0xc012000000000000, 0xc016000000000000, 0xc01a000000000000, 0xc01e000000000000]

theorem fac_words : ((List.range 8).all fun k =>
    decodes (facPC.getD k 0) (k + 1) && decodes (facNC.getD k 0) (-k) &&
    decodes (facPA.getD k 0) (k + 3 / 2) && decodes (facNA.getD k 0) (-1 / 2 - k)) = true := by
  decide +kernel

/-- The slot `k + 1`: `x - c` when in range, else `1`. -/
noncomputable def tgFac (pos : Bool) (x r : Binary64) (k : ℕ) : Binary64 :=
  if pos then (if decide (f64w (facPA.getD k 0) < r) then x - f64w (facPC.getD k 0) else f64w wOne64)
  else (if decide (r < f64w (facNA.getD k 0)) then x - f64w (facNC.getD k 0) else f64w wOne64)

/-- `n = round(x)`, `t = x - n`. -/
noncomputable def tgR (x : Binary64) : Binary64 := (x + f64w wMagic) - f64w wMagic
noncomputable def tgTt (x : Binary64) : Binary64 := x - tgR x

/-- The cell at `u` (`|u| ≤ 1/2`), `≈ Γ(1 + u)`: `y = 32·u`, `k = round(y)`, `z = y - k`. -/
noncomputable def tgGc (u : Binary64) : Binary64 × Binary64 :=
  let y := u * f64w w32
  tgCell (y - ((y + f64w wMagic) - f64w wMagic)) (tgIdx (y + f64w wMagic))

/-- The cell at `t`. -/
noncomputable def tgG (x : Binary64) : Binary64 × Binary64 := tgGc (tgTt x)

/-- **The middle path.** -/
noncomputable def tgMid (nf : Bool) (x : Binary64) : Binary64 :=
  let g := tgG x
  let gh := g.1 + g.2
  let gl := (g.1 - gh) + g.2
  let pos := decide (f64w wHalf64 < tgR x)
  let p := ddChain nf (if pos then (gh, gl) else (tgTt x, f64w 0))
    ((List.range 8).map fun k => tgFac pos x (tgR x) k)
  if pos then p.1 + p.2 else (ddDiv nf gh gl p.1 p.2).1 + (ddDiv nf gh gl p.1 p.2).2

end Mathri.Tgamma
