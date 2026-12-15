/-
What the certificates of the axioms `Mathri.TMD.sinpif_cell`, `cospif_cell` and `tanpif_cell`
check, besides their regions (`Mathri.Pi.F32.CR.CellPoly.CertPi`, `CertTan`, `CertNear`).

* `RotCellOK`: a region of rotations (`sin`, `cos`) checked against the 25-bit grid, and its
  constants.
* `TnCellOK`: a region of `tan` or of the identity checked against the 25-bit grid, its start and
  step.
* `NCell`, `nearOK`: the listed inputs, each checked alone in its cell.
* `dirOK`, `modeOK`, `noHit23`, `multOK`: the inputs whose reduced argument is that of a listed
  input are listed (`listedAt`).

What they say about real numbers is `Mathri.Pi.F32.CR.CellPoly.CertReal`.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.CertLaneRot
public import Mathri.Pi.F32.CR.CellPoly.CertLaneTn
public import Mathri.Pi.F32.CR.TanStart
public import Mathri.Pi.F32.CR.PiCell
public import Mathri.F32.CellPoly
public import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Pi.F32.CR.CellPoly

open Mathri.LaneGeo Mathri.F32 Mathri.Pi.F32.CR
open Mathri.CellPoly (g25Q)

/-! ## Regions -/

/-- A region of rotations by `d = π·2^-s` from `φ0` (`Mathri.Pi.F32.CR.phi0 sw s n0`), checked
against the 25-bit grid, with `P = 96`, `M = 60`; the constants as in `Mathri.Pi.F32.CR.PiOK`;
its listed lanes satisfy `hh`. -/
structure RotCellOK (R : RegionR) (sw : Bool) (s n0 kp kn : ℕ) (hh : ℕ → Bool) : Prop where
  ok : R.CellOK
  parts : R.parts ≠ []
  P : R.C.P = 96
  M : R.C.M = 60
  cs : trigPiListOK 96 s 1 R.cs = true
  c : trigPiQ 96 s (2 ^ R.cs.length) R.c = true
  st0 : trigPiSt sw 96 s n0 kp kn R.st0.aLo R.st0.aHi R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 150 + kp
  hard : R.hard.all hh = true

/-- A region of `cnt` lanes `f(π·(n0 + J)·2^-s)/2^e0`, `f = tan` or the identity (`lin`), checked
against the 25-bit grid in the binades of `E`, with `P = 96`, `M = 60`; its listed lanes satisfy
`hh`. A region of one lane may have no step. -/
structure TnCellOK (R : RegionTn) (s n0 cnt e0 E : ℕ) (lin : Bool) (hh : ℕ → Bool) : Prop where
  ok : R.CellOK
  hP : R.C.P = 96
  hM : R.C.M = 60
  hlin : R.G.lin = lin
  he0 : R.G.e0 = e0
  hE : R.C.E = E
  lanes : R.nb * 2 ^ R.G.L = cnt
  start : ∃ q, startOK R s n0 q = true
  geo : geoOK R.G s = true ∨ (R.G.ul = 0 ∧ cnt = 1)
  hard : R.hard.all hh = true

/-! ## The listed inputs -/

/-- A listed input `w`, `k ± t` (`-` when `neg`), `t = n·2^-s ≤ 1/2`, its cell `c`, and the
enclosures `q` of `2^(96+kn)·cos(πt)` and `2^(96+kn)·sin(πt)`. -/
structure NCell where
  w : ℕ
  k : ℕ
  neg : Bool
  n : ℕ
  s : ℕ
  kn : ℕ
  c : ℕ
  q : RQ

/-- The input of a cell. -/
def NCell.x (c : NCell) : ℚ :=
  if c.neg then (c.k : ℚ) - (c.n : ℚ) / 2 ^ c.s else (c.k : ℚ) + (c.n : ℚ) / 2 ^ c.s

/-- `|f(πt)|` in the cell `c`: `f` is `sin` (`fn = 0`), `cos` (`1`) or `tan` (`2`). -/
def ncellVal (fn : ℕ) (c : NCell) : Bool :=
  match fn with
  | 0 => decide (g25Q c.c * 2 ^ (96 + c.kn) < (c.q.sLo : ℚ)) &&
      decide ((c.q.sHi : ℚ) < g25Q (c.c + 1) * 2 ^ (96 + c.kn))
  | 1 => decide (g25Q c.c * 2 ^ (96 + c.kn) < (c.q.cLo : ℚ)) &&
      decide ((c.q.cHi : ℚ) < g25Q (c.c + 1) * 2 ^ (96 + c.kn))
  | _ => Nat.blt 0 c.q.cLo && decide (g25Q c.c * c.q.cHi < (c.q.sLo : ℚ)) &&
      decide ((c.q.sHi : ℚ) < g25Q (c.c + 1) * c.q.cLo)

/-- A listed input, checked alone: its word decodes to `k ± t`, it is listed with the cell `c`,
and `|f(πt)|` lies in that cell. -/
def ncellOK (fn : ℕ) (near : List (ℕ × ℕ)) (c : NCell) : Bool :=
  decodes c.w c.x && near.lookup c.w == some c.c &&
    trigPiOK 96 c.s c.n 0 c.kn c.q.cLo c.q.cHi c.q.sLo c.q.sHi && ncellVal fn c

/-- Every listed input has a cell that passes. -/
def nearOK (fn : ℕ) (near : List (ℕ × ℕ)) (cells : List NCell) : Bool :=
  cells.all (ncellOK fn near) && near.all (fun p => cells.any (·.w == p.1))

/-! ## Reduced arguments -/

/-- The word `w` is listed in `near` and decodes to `v`. -/
def listedAt (near : List (ℕ × ℕ)) (w : ℕ) (v : ℚ) : Bool :=
  Nat.blt w (2 ^ 31) && (near.lookup w).isSome && decodes w v

/-- The word of `n·2^-s`, `2^23 ≤ n < 2^24` or `s = 149`. -/
def wordNS (p : ℕ × ℕ) : ℕ := if p.1 < 2 ^ 23 then p.1 else (150 - p.2) * 2 ^ 23 + (p.1 - 2 ^ 23)

/-- Every `n·2^-s` of `L` is a binary32 input listed in `near`. -/
def dirOK (near L : List (ℕ × ℕ)) : Bool :=
  L.all fun p => listedAt near (wordNS p) ((p.1 : ℚ) / 2 ^ p.2)

/-- `M·2^s` for the input `M·2^-k = C·2^-k ± n·2^-s`. -/
def modeY (k C : ℕ) (plus : Bool) (p : ℕ × ℕ) : ℕ :=
  if plus then C * 2 ^ p.2 + p.1 * 2 ^ k else C * 2 ^ p.2 - p.1 * 2 ^ k

/-- Every input `M·2^-k = C·2^-k ± n·2^-s`, `2^23 ≤ M < 2^24`, `n·2^-s` of `L`, is listed in
`near`. -/
def modeOK (near L : List (ℕ × ℕ)) (k C : ℕ) (plus : Bool) : Bool :=
  L.all fun p => modeY k C plus p % 2 ^ p.2 != 0 ||
    Nat.blt (modeY k C plus p / 2 ^ p.2) (2 ^ 23) || Nat.ble (2 ^ 24) (modeY k C plus p / 2 ^ p.2) ||
    listedAt near ((150 - k) * 2 ^ 23 + (modeY k C plus p / 2 ^ p.2 - 2 ^ 23))
      (((modeY k C plus p / 2 ^ p.2 : ℕ) : ℚ) / 2 ^ k)

/-- No multiple of `2^-23` is one of `L`. -/
def noHit23 (L : List (ℕ × ℕ)) : Bool := L.all fun p => p.1 * 2 ^ 23 % 2 ^ p.2 != 0

/-- Every `r = n·2^-s` of `L` that is a multiple of `2^-23` is none of `2^-22`, lies below `1`,
and the inputs `1 + r` and `2 - r` are listed in `near`. -/
def multOK (near L : List (ℕ × ℕ)) : Bool :=
  L.all fun p => p.1 * 2 ^ 23 % 2 ^ p.2 != 0 ||
    (p.1 * 2 ^ 22 % 2 ^ p.2 != 0 && Nat.blt p.1 (2 ^ p.2) &&
      listedAt near (127 * 2 ^ 23 + p.1 * 2 ^ 23 / 2 ^ p.2) (1 + (p.1 : ℚ) / 2 ^ p.2) &&
      listedAt near (127 * 2 ^ 23 + (2 ^ 23 - p.1 * 2 ^ 23 / 2 ^ p.2)) (2 - (p.1 : ℚ) / 2 ^ p.2))

end Mathri.Pi.F32.CR.CellPoly
