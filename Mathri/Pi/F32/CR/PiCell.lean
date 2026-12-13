/-
The kernel checks of the binary32 `sinpi` and `cospi` table-maker's dilemma
(`Mathri.Pi.F32.CR.PiCert`).

* `pcellOK`: one hard case checked directly: `sin(πt)` or `cos(πt)`, `t ≤ 1/2` a function of the
  input, lies strictly between the midpoints around its listed result, by `trigPiOK`.
* `memR`: membership in a list of reduced arguments of hard cases, `(n, s)` for `n·2^-s`
  (`Mathri.Pi.F32.CR.PiCells.sinHardR`, `cosHardA`).
* `PiOK`: what `Mathri.Pi.F32.CR.TMDPiLanes` needs of a region.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Pi.F32.CR.TMD
public import Mathri.Pi.F32.CR.PiEnc

@[expose] public section

namespace Mathri.Pi.F32.CR

open Mathri.F32 Mathri.LaneGeo
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ)

/-! ## Cells -/

/-- A hard case: the input word `w`, the argument `t = n·2^-s` (`mode` 0: `t = a`; 1: `t = 1 - a`,
`sin(πa) = sin(πt)`; 2: `t = a - 1/2`, `cos(πa) = -sin(πt)`), the cell of the result
`±Ng·2^(kk-47)`, and the enclosures `q` of `2^96·cos(πt)` and `2^96·sin(πt)`. -/
structure PCell where
  w : ℕ
  n : ℕ
  s : ℕ
  mode : ℕ
  Ng : ℕ
  kk : ℕ
  q : RQ

/-- The argument `t = n·2^-s` of the cell against the input `xn/xd`. -/
def pargOK (mode n s xn xd : ℕ) : Bool :=
  match mode with
  | 0 => xn * 2 ^ s == n * xd
  | 1 => Nat.ble xn xd && n * xd == (xd - xn) * 2 ^ s
  | _ => Nat.ble xd (2 * xn) && 2 * n * xd == (2 * xn - xd) * 2 ^ s

/-- Whether the cell's value is `cos(πt)` (else `±sin(πt)`). -/
def pcos (fn : PiFn) (mode : ℕ) : Bool := fn == .cos && mode == 0

/-- `f(a)` lies strictly between the midpoints around `±Ng·2^(kk-47)`, `-` for mode 2. -/
def pcellOK (fn : PiFn) (c : PCell) : Bool :=
  Nat.ble (2 ^ 23) c.Ng && Nat.blt c.Ng (2 ^ 24) && Nat.ble 1 c.kk && Nat.ble c.kk 30 &&
    Nat.blt 0 (wordQ c.w).2 && Nat.ble c.mode 2 && (fn != .sin || Nat.ble c.mode 1) &&
    (fn != .cos || c.mode != 1) &&
    pargOK c.mode c.n c.s (wordQ c.w).1 (wordQ c.w).2 && trigPiQ 96 c.s c.n c.q &&
    (if pcos fn c.mode then
      Nat.blt (cellLo c.Ng c.kk * 2 ^ 48) c.q.cLo && Nat.blt c.q.cHi (cellHi c.Ng c.kk * 2 ^ 48)
    else
      Nat.blt (cellLo c.Ng c.kk * 2 ^ 48) c.q.sLo && Nat.blt c.q.sHi (cellHi c.Ng c.kk * 2 ^ 48))

/-- A hard case of `hard`: the word decodes to `wordQ`, and `f(a)` lies in the cell of its listed
result. -/
def hardPCellOK (fn : PiFn) (hard : List (ℕ × ℕ)) (c : PCell) : Bool :=
  Nat.blt c.w 0x4b800000 &&
    Mathri.F32.decodes c.w ((wordQ c.w).1 / (wordQ c.w).2 : ℚ) && pcellOK fn c &&
    hard.lookup c.w == some (cellWord (c.mode == 2) c.Ng c.kk) &&
    Mathri.F32.decodes (cellWord (c.mode == 2) c.Ng c.kk) (cellQ (c.mode == 2) c.Ng c.kk)

/-! ## The reduced hard arguments -/

/-- `u·2^-s` is one of `L`. -/
def memR (L : List (ℕ × ℕ)) (u s : ℕ) : Bool := L.any (fun p => u * 2 ^ p.2 == p.1 * 2 ^ s)

/-! ## Regions -/

/-- A region of rotations by `d = π·2^-s` from `φ0`: its checks (of points when `pt`); the
constants `cos`, `sin` at `2^i·d`, and the block scalars at lane 0 times `2^kn/2^kp`,
`E0 + kn = 150 + kp`: `sin`, `cos` at `π·n0·2^-s` (`sw`), or `cos`, `sin` there, the scalars of
`φ0 = π/2 - π·n0·2^-s`. -/
structure PiOK (R : RegionR) (pt sw : Bool) (s n0 kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = 96
  M : R.C.M = 60
  pt : R.C.pt = pt
  Kx : R.Kx = R.C.K
  Mx : R.Mx = 60
  cs : trigPiListOK 96 s 1 R.cs = true
  c : trigPiQ 96 s (2 ^ R.cs.length) R.c = true
  st0 : trigPiSt sw 96 s n0 kp kn R.st0.aLo R.st0.aHi R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 150 + kp

end Mathri.Pi.F32.CR
