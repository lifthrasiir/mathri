/-
The axiom of `mathri_erff_cr` (docs/erff.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every positive binary32
below `0x1.f64p1` by `tools/tmd/tmd_erff_cell.c 50` with MPFR.

For a finite binary32 `x` with `0 < x < 0x1.f64p1`, either `x` is listed in `erffCellNear` with
the cell `n` that holds `erf x`, or the cell of `erf x` holds every real within `2^-50·erf x` of
it. A positive real in that cell rounds like `erf x` in every mode
(`Mathri.F32.isRound_of_cell_signed`), and the program's kernel lies within `2^-50·erf x` of
`erf x`. `erf` is odd: the negative inputs use the cell of `|x|`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_erff_cell tools/tmd/tmd_erff_cell.c -lmpfr -lgmp -lpthread
    ./tmd_erff_cell 50 | diff - <(sed -n '/^-- BEGIN erffCellNear/,/^-- END erffCellNear/p' Mathri/Erf/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The positive inputs whose `erf x` lies within `2^-50·erf x` of the 25-bit grid, with the cell
of `erf x`. -/
def erffCellNear : List (Nat × Nat) := [
-- BEGIN erffCellNear
  (0x33a7f929, 1736119098),
  (0x358e9d2d, 1799477347),
  (0x36aea466, 1837768717),
  (0x371697f0, 1850989159),
  (0x3940ead6, 1924357671),
  (0x39c0057d, 1941002385),
  (0x3f659229, 2123837096)
-- END erffCellNear
]

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`(0, 0x1.f64p1)` are exactly the words the tool enumerates. -/
def ErffCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 0 < val x → val x < 2009 / 512 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < FloatLib.Numerics.erf (val x) ∧ FloatLib.Numerics.erf (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < FloatLib.Numerics.erf (val x) - 1 / 2 ^ 50 * FloatLib.Numerics.erf (val x) ∧
        FloatLib.Numerics.erf (val x) + 1 / 2 ^ 50 * FloatLib.Numerics.erf (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_erff_cell.c 50`. -/
axiom erff_cell : ErffCell erffCellNear

end Mathri.TMD
