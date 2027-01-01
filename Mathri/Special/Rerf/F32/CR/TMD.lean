/-
The axiom of `mathri_rerff_cr` (docs/rerf.md): the table-maker's dilemma of `1/erf` on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 from `1858553·2^-149`
(the first at which `1/erf` is not past `2^128`) up to `31/8` by `tools/tmd/tmd_rerff_cell.c 49` with MPFR.

For a finite binary32 `x` with `1858553·2^-149 ≤ x < 31/8`, either `x` is listed in `rerffCellNear` with
the cell `n` that holds `1/erf x`, or the cell of `1/erf x` holds every real within `2^-49/erf x` of it.
A positive real in that cell rounds like `1/erf x` in every mode (`Mathri.F32.isRound_of_cell_signed`), and
the program's kernel lies within `2^-49/erf x` of `1/erf x`. `1/erf` is odd: the negative inputs use the cell
of `|x|`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_rerff_cell tools/tmd/tmd_rerff_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_rerff_cell 49 | diff - <(sed -n '/^-- BEGIN rerffCellNear/,/^-- END rerffCellNear/p' Mathri/Special/Rerf/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Rerf.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats
open Mathri.Special.Rerf (rerf)

/-- The inputs whose `1/erf x` lies within `2^-49/erf x` of the 25-bit grid, with the cell of `1/erf x`. -/
def rerffCellNear : List (Nat × Nat) := [
-- BEGIN rerffCellNear
  (0x34fbe645, 2479694443),
  (0x356ede52, 2464565877),
  (0x3643eb50, 2435347092),
  (0x3668d505, 2431837684),
  (0x36694c19, 2431772496),
  (0x37862ec1, 2393954134),
  (0x37dd38d0, 2382793325),
  (0x38eb3a28, 2347618699),
  (0x392427ca, 2338443075),
  (0x3be69ab5, 2247604715),
  (0x3c2f51e8, 2236304023),
  (0x3cf0788b, 2212704360),
  (0x3d6994c8, 2196887141),
  (0x3dd037bb, 2182604332),
  (0x3eba8f3b, 2152015786),
  (0x3f747619, 2134311312),
  (0x4032c898, 2130707739),
  (0x406c3c40, 2130706434)
-- END rerffCellNear
]

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`[1858553·2^-149, 31/8)` are exactly the words the tool enumerates. -/
def RerffCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1858553 / 2 ^ 149 ≤ val x → val x < 31 / 8 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < rerf (val x) ∧ rerf (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < rerf (val x) - 1 / 2 ^ 49 * rerf (val x) ∧
        rerf (val x) + 1 / 2 ^ 49 * rerf (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_rerff_cell.c 49`. -/
axiom rerff_cell : RerffCell rerffCellNear

end Mathri.TMD
