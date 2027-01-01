/-
The axiom of `mathri_expx2f_cr` and `mathri_expx2f_in` (docs/expx2.md): the table-maker's dilemma on the
25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32
`2^-13 ≤ x < 0x1.2d6acp3` by `tools/tmd/tmd_ndtrf_cell.c expx2f 50` with MPFR.

For such an `x`, either `x` is listed in `expx2fCellNear` (by its word) with the cell `n` that holds
`e^(x²)`, or the cell of that value holds every real within `2^-50` of it, relatively
(`Mathri.Special.Ndtr.NearCell`).

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_ndtrf_cell tools/tmd/tmd_ndtrf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_ndtrf_cell expx2f 50 | diff - <(sed -n '/^-- BEGIN expx2fCellNear/,/^-- END expx2fCellNear/p' Mathri/Special/Expx2/F32/CR/TMD.lean)
-/
module

public import Mathri.Special.Ndtr.F32.Near
public import Mathri.Special.Expx2.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.Special.Ndtr

/-- The inputs whose value lies within `2^-50` of the 25-bit grid, relatively, with its cell. -/
def expx2fCellNear : List (Nat × Nat) := [
-- BEGIN expx2fCellNear
  (0x39ffffff, 2130706435),
  (0x3a7ffffc, 2130706447),
  (0x3afffff0, 2130706495),
  (0x3b3fffe5, 2130706575),
  (0x3c2952d5, 2130708224),
  (0x3f321d6d, 2141153404),
  (0x3f502b3e, 2146429559)
-- END expx2fCellNear
]

/-- The range of the axiom. -/
def expx2fDom (x : ℝ) : Prop := 1 / 2 ^ 13 ≤ x ∧ x < 9876832 / 2 ^ 20

/-- **The axiom**, decided by `tools/tmd/tmd_ndtrf_cell.c expx2f 50`. -/
axiom expx2f_cell : NearCell Mathri.Special.Expx2.expx2 expx2fDom 50 expx2fCellNear

end Mathri.TMD
