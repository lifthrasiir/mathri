/-
The axiom of `mathri_expmx2f_cr` and `mathri_expmx2f_in` (docs/expmx2.md): the table-maker's dilemma on the
25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32
`2^-13 ≤ x < 0x1.48p3` by `tools/tmd/tmd_ndtrf_cell.c expmx2f 50` with MPFR.

For such an `x`, either `x` is listed in `expmx2fCellNear` (by its word) with the cell `n` that holds
`e^(-x²)`, or the cell of that value holds every real within `2^-50` of it, relatively
(`Mathri.Special.Ndtr.NearCell`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_ndtrf_cell tools/tmd/tmd_ndtrf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_ndtrf_cell expmx2f 50 | diff - <(sed -n '/^-- BEGIN expmx2fCellNear/,/^-- END expmx2fCellNear/p' Mathri/Special/Expmx2/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Ndtr.F32.Near
public import Mathri.Special.Expmx2.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.Special.Ndtr

/-- The inputs whose value lies within `2^-50` of the 25-bit grid, relatively, with its cell. -/
def expmx2fCellNear : List (Nat × Nat) := [
-- BEGIN expmx2fCellNear
  (0x3a07c3b7, 2130706422),
  (0x3a232b2c, 2130706419),
  (0x3a800002, 2130706400),
  (0x3b000008, 2130706304),
  (0x3b40001b, 2130706144),
  (0x3bc38d60, 2130705236),
  (0x3bcfecd7, 2130705080),
  (0x3be16d3d, 2130704843),
  (0x3c3389c2, 2130702403),
  (0x3ce84beb, 2130679461),
  (0x3d5de82e, 2130608090),
  (0x3e47d76b, 2129452491),
  (0x3fecfb76, 2047469546)
-- END expmx2fCellNear
]

/-- The range of the axiom. -/
def expmx2fDom (x : ℝ) : Prop := 1 / 2 ^ 13 ≤ x ∧ x < 41 / 4

/-- **The axiom**, decided by `tools/tmd/tmd_ndtrf_cell.c expmx2f 50`. -/
axiom expmx2f_cell : NearCell Mathri.Special.Expmx2.expmx2 expmx2fDom 50 expmx2fCellNear

end Mathri.TMD
