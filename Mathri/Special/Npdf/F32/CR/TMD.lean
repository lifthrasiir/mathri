/-
The axiom of `mathri_npdff_cr` and `mathri_npdff_in` (docs/npdf.md): the table-maker's dilemma on the
25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32
`2^-13 ≤ x < 0x1.dp3` by `tools/tmd/tmd_ndtrf_cell.c npdff 49` with MPFR.

For such an `x`, either `x` is listed in `npdffCellNear` (by its word) with the cell `n` that holds
`e^(-x²/2)/√(2π)`, or the cell of that value holds every real within `2^-49` of it, relatively
(`Mathri.Special.Ndtr.NearCell`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_ndtrf_cell tools/tmd/tmd_ndtrf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_ndtrf_cell npdff 49 | diff - <(sed -n '/^-- BEGIN npdffCellNear/,/^-- END npdffCellNear/p' Mathri/Special/Npdf/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Ndtr.F32.Near
public import Mathri.Special.Npdf.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.Special.Ndtr

/-- The inputs whose value lies within `2^-49` of the 25-bit grid, relatively, with its cell. -/
def npdffCellNear : List (Nat × Nat) := [
-- BEGIN npdffCellNear
  (0x390c335d, 2107147347),
  (0x390c335e, 2107147346),
  (0x399f8681, 2107147345),
  (0x3a00f454, 2107147343),
  (0x3b2ece8e, 2107147251),
  (0x3cb75b0c, 2107140641),
  (0x3e48a98a, 2106638216),
  (0x3e9474dd, 2106045243),
  (0x3eb39d0b, 2105549612),
  (0x3fe7abd7, 2067636847),
  (0x40b3fd0e, 1724808661)
-- END npdffCellNear
]

/-- The range of the axiom. -/
def npdffDom (x : ℝ) : Prop := 1 / 2 ^ 13 ≤ x ∧ x < 29 / 2

/-- **The axiom**, decided by `tools/tmd/tmd_ndtrf_cell.c npdff 49`. -/
axiom npdff_cell : NearCell Mathri.Special.Npdf.npdf npdffDom 49 npdffCellNear

end Mathri.TMD
