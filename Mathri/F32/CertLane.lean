/-
The lanes of `arctan` (`Mathri.LaneGeo.checkA`) checked against the cells of the 25-bit grid
(`Mathri.F32.g25`): no lane's enclosure, widened by its margin, may hold a point of the grid of
binary32 values and midpoints of its binade (`gridC`).

* `blockCellT`: `Mathri.LaneGeo.blockT` with every lane checked against the points of `gridC`.
* `checkCellA`: the blocks of one part of a region, as `checkA` runs them.
* `RegionA.CellOK`: a region of such checks, whose excepted lanes are all listed (`hard`);
  `RegionA.cellNear`: a listed lane checked with no margin, in a given cell.

What they say about real numbers is `Mathri.F32.CertLaneReal`. This module imports
no real analysis, so that the certificates, which only run the checks, load little.
-/
module

public import Mathri.F32.LaneAtan
public import Mathri.F32.ScaleCell

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-- The check of one block of `m` lanes with scalars `v` against the points of the 25-bit grid. -/
def blockCellT (C : TCfg) (m : Nat) (los his : List Nat) (ks : List Nat) (v : TView) : Bool :=
  let lo := blockLo C m los his v
  let hi := blockHi C m los his v
  let mg := rowCl C.W C.M m hi C.K
  viewOK C m los his v && small C.W (C.P + 2) m lo && small C.W (C.P + 2) m hi &&
    allGe C.W (C.P - 1) m lo &&
    (allGe C.W (C.P + 1) m lo || sepRow C.W true (gridC C.P C.E 1) m lo hi mg ks) &&
    (allGe C.W C.P m lo || sepRow C.W true (gridC C.P C.E 0) m lo hi mg ks) &&
    (small C.W (C.P + 1) m hi || sepRow C.W true (gridC C.P C.E 2) m lo hi mg ks)

/-- `k` blocks of `arctan` from block `b`, from `t`, against the 25-bit grid; the enclosure after
them must lie in `tEnd`. -/
def blocksCellA (C : TCfg) (G : ACfg) (rows : List Nat) (exc : List (Nat × Nat))
    (tEnd : Nat × Nat) : Nat → Nat → Nat × Nat → Bool
  | 0, _, t => Nat.ble tEnd.1 t.1 && Nat.ble t.2 tEnd.2
  | k + 1, b, t => blockCellT C (2 ^ G.L) rows rows (excAt exc b) (aviewAt C G b t) &&
      blocksCellA C G rows exc tEnd k (b + 1) (stepA C.D (aviewAt C G b t))

/-- The check of blocks `b0 … b0 + nb - 1` against the 25-bit grid, from `t0` at block `b0`,
ending inside `tEnd`. -/
def checkCellA (C : TCfg) (G : ACfg) (exc : List (Nat × Nat)) (b0 nb : Nat) (t0 tEnd : Nat × Nat) :
    Bool :=
  acfgOK C G && blocksCellA C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0

/-- Lane `j` of block `b` (from `t` at the block), in the binade `dd`, checked with no margin
against the points of the 25-bit grid, strictly inside the cell `n`: the proof of a listed
input. -/
def nearCellA (C : TCfg) (G : ACfg) (b : Nat) (t : Nat × Nat) (j dd n : Nat) : Bool :=
  let rows := aRows C.W C.P G.L G.Dn
  let v := aviewAt C G b t
  let lo := lane C.W j (blockLo C (2 ^ G.L) rows rows v)
  let hi := lane C.W j (blockHi C (2 ^ G.L) rows rows v)
  let s := gridC C.P C.E dd
  viewOK C (2 ^ G.L) rows rows v && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1)) lo &&
    Nat.blt hi (pow2 (C.P + dd)) && decide (SepPt s lo hi 0) &&
    cellIdxS C.P C.E s ((hi + 2 ^ s) / 2 ^ s - 1) == n

/-- A region of `arctan` checked against the 25-bit grid: `RegionA.OK` with `checkCellA`, every
excepted lane listed in `hard` (`Kx`, `Mx` unused). -/
structure RegionA.CellOK (R : RegionA) : Prop where
  cover : R.covers = true
  parts : ∀ i < R.parts.length, checkCellA R.C R.G R.exc (R.parts.getD i (0, 0, (0, 0))).1
    (R.parts.getD i (0, 0, (0, 0))).2.1 (R.parts.getD i (0, 0, (0, 0))).2.2 (R.target i) = true
  exc : R.exc.all (fun p => R.hard.contains (p.1 * 2 ^ R.G.L + p.2)) = true

/-- A listed lane `J` of a region lies, with no margin, in the cell `n`. -/
def RegionA.cellNear (R : RegionA) (J n : Nat) : Bool :=
  [0, 1, 2].any fun dd =>
    nearCellA R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)) (J % 2 ^ R.G.L) dd n

end Mathri.LaneGeo
