/-
The lanes of `sin` as rotations (`Mathri.LaneGeo.checkR`) checked against the cells of the 25-bit
grid (`Mathri.F32.g25`): no lane's enclosure, widened by its margin, may hold a point of the grid of
binary32 values and midpoints of its binade (`Mathri.LaneGeo.gridC`).

* `blockHCell`: `Mathri.LaneGeo.blockH` with every lane checked against the points of `gridC`.
* `checkRCell`: the blocks of one part of a region, as `checkR` runs them.
* `RegionR.CellOK`: a region of such checks, whose excepted lanes are all listed (`hard`).

What they say about real numbers is `Mathri.Pi.F32.CR.CellPoly.CertLaneRotReal`. This module imports
no real analysis, so that the certificates, which only run the checks, load little.
-/
module

public import Mathri.F32.LaneRot
public import Mathri.F32.CertLane

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-- The check of one block with scalars `st` against the points of the 25-bit grid. -/
def blockHCell (C : HCfg) (n cL cH dL dH : Nat) (ks : List Nat) (st : HSt) : Bool :=
  let lo := rowLoH C.W C.P n C.sg cL dL dH st
  let hi := rowHiH C.W C.P n C.sg cH dL dH st
  let mg := rowCl C.W C.M n hi C.K
  Nat.blt st.aLo (pow2 C.Q) && Nat.blt st.aHi (pow2 C.Q) && Nat.blt st.bLo (pow2 C.Q) &&
    Nat.blt st.bHi (pow2 C.Q) && (C.sg || (Nat.ble st.bHi st.aLo && Nat.ble st.bLo st.aHi)) &&
    small C.W (C.P + 2) n lo && small C.W (C.P + 2) n hi && allGe C.W (C.P - 1) n lo &&
    (allGe C.W (C.P + 1) n lo || sepRow C.W true (gridC C.P st.E 1) n lo hi mg ks) &&
    (allGe C.W C.P n lo || sepRow C.W true (gridC C.P st.E 0) n lo hi mg ks) &&
    (small C.W (C.P + 1) n hi || sepRow C.W true (gridC C.P st.E 2) n lo hi mg ks)

/-- Blocks `b, b + 1, …` (`k` of them), from the scalars `st` of block `b`, against the 25-bit
grid. -/
def blocksRCell (C : HCfg) (n : Nat) (r c : RQ) (exc : List (Nat × Nat)) : Nat → Nat → HSt → Bool
  | 0, _, _ => true
  | k + 1, b, st => blockHCell C n r.cLo r.cHi r.sLo r.sHi (excAt exc b) st &&
      blocksRCell C n r c exc k (b + 1) (stepR C.P c st)

/-- The check of blocks `b0 … b0 + nb - 1` against the 25-bit grid, as `checkR` runs them. -/
def checkRCell (C : HCfg) (cs : List RQ) (st0 : HSt) (c : RQ) (exc : List (Nat × Nat))
    (b0 nb : Nat) : Bool :=
  let rr := rotRows C.W C.P (C.P + 2) cs 1 (RQ.one C.P) true
  rr.2 && C.sg && Nat.ble (C.P + C.Q + 4) C.W && Nat.ble (2 * (C.P + 2) + 7) C.W &&
    Nat.ble 26 C.P && Nat.ble C.M (C.P + 2) && Nat.blt C.K (pow2 (C.P + 2)) &&
    blocksRCell C (pow2 cs.length) rr.1 c exc nb b0 (chainR C.P c b0 st0)

/-- A region of rotations checked against the 25-bit grid: `RegionR.OK` with `checkRCell`, every
excepted lane listed in `hard` (`Kx`, `Mx` unused). -/
structure RegionR.CellOK (R : RegionR) : Prop where
  cover : R.covers = true
  parts : ∀ p ∈ R.parts, checkRCell R.C R.cs R.st0 R.c R.exc p.1 p.2 = true
  exc : R.exc.all (fun p => R.hard.contains (p.1 * 2 ^ R.cs.length + p.2)) = true

end Mathri.LaneGeo
