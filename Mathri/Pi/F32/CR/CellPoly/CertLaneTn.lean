/-
The lanes of `tan` and of the identity (`Mathri.LaneGeo.checkTn`) checked against the cells of the
25-bit grid (`Mathri.F32.g25`), with the blocks of `Mathri.LaneGeo.blockCellT`.

* `checkCellTn`: the blocks of one part of a region, as `checkTn` runs them.
* `RegionTn.CellOK`: a region of such checks, whose excepted lanes are all listed (`hard`).

What they say about real numbers is `Mathri.Pi.F32.CR.CellPoly.CertLaneTnReal`. This module imports
no real analysis, so that the certificates, which only run the checks, load little.
-/
module

public import Mathri.F32.LaneTan
public import Mathri.F32.CertLane

@[expose] public section

namespace Mathri.LaneGeo

/-- `k` blocks from block `b`, from `t`, against the 25-bit grid; the enclosure after them must lie
in `tEnd`. -/
def blocksCellTn (C : TCfg) (G : TnCfg) (rows : List Nat) (exc : List (Nat × Nat))
    (tEnd : Nat × Nat) : Nat → Nat → Nat × Nat → Bool
  | 0, _, t => Nat.ble tEnd.1 t.1 && Nat.ble t.2 tEnd.2
  | k + 1, b, t => tnOK C G t && blockCellT C (2 ^ G.L) rows rows (excAt exc b) (tnAt C G t) &&
      blocksCellTn C G rows exc tEnd k (b + 1) (stepA C.D (tnAt C G t))

/-- The check of blocks `b0 … b0 + nb - 1` against the 25-bit grid, from `t0` at block `b0`,
ending inside `tEnd`. -/
def checkCellTn (C : TCfg) (G : TnCfg) (exc : List (Nat × Nat)) (b0 nb : Nat)
    (t0 tEnd : Nat × Nat) : Bool :=
  tncfgOK C G && blocksCellTn C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0

/-- A region of `tan` or the identity checked against the 25-bit grid: `RegionTn.OK` with
`checkCellTn`, every excepted lane listed in `hard` (`Kx`, `Mx` unused). -/
structure RegionTn.CellOK (R : RegionTn) : Prop where
  cover : R.covers = true
  parts : ∀ i < R.parts.length, checkCellTn R.C R.G R.exc (R.parts.getD i (0, 0, (0, 0))).1
    (R.parts.getD i (0, 0, (0, 0))).2.1 (R.parts.getD i (0, 0, (0, 0))).2.2 (R.target i) = true
  exc : R.exc.all (fun p => R.hard.contains (p.1 * 2 ^ R.G.L + p.2)) = true

end Mathri.LaneGeo
