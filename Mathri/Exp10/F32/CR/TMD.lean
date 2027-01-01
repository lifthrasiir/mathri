/-
The axiom of `mathri_exp10f_cr` (docs/exp10f.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 input by
`tools/tmd/tmd_exp10f.c cell 1 49` with MPFR.

For a finite binary32 `x` with `-150·log10 2 < x < 128·log10 2`, `2^-27 ≤ |x|` and `x` none of the
integers `1 … 10` (where `10^x` is a binary32, `exp10fExact`), either `x` is listed in
`exp10fCellNear` with the cell `n` that holds `10^x`, or the cell of `10^x` holds every real within
`b(x) = 2^-49·10^x` of it. A real in the cell of `10^x` rounds like `10^x` in every mode
(`Mathri.F32.roundAt_cell`), and the program's result lies within `b(x)` of `10^x` for the inputs
that are not listed. The other inputs need no axiom: the program has its own branch for
`|x| < 2^-27`, and returns `10^x` exactly at the integers `1 … 10`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_exp10f tools/tmd/tmd_exp10f.c -lmpfr -lgmp -lpthread
    ./tmd_exp10f cell 1 49 | diff - <(sed -n '/^-- BEGIN exp10fCellNear$/,/^-- END exp10fCellNear$/p' Mathri/Exp10/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `10^x` lies within `exp10fCellB` of the 25-bit grid, with the cell of `10^x`. -/
def exp10fCellNear : List (Nat × Nat) := [
-- BEGIN exp10fCellNear
  (0x32de5bd8, 2130706432),
  (0x335e5bd8, 2130706434),
  (0x33de5bd7, 2130706436),
  (0x34d07615, 2130706446),
  (0x35b1311f, 2130706482),
  (0x374a60e0, 2130706897),
  (0x3772c43e, 2130706991),
  (0x3a01e531, 2130725584),
  (0x3ac2bd48, 2130763926),
  (0x3c705a2d, 2131282825),
  (0x3c8371be, 2131337876),
  (0x3d14d956, 2132170691),
  (0x3d781ef5, 2133217619),
  (0x3d7cf6f1, 2133270212),
  (0x3e34fc89, 2139132927),
  (0x417d7f60, 3012331531),
  (0x420b5f5d, 4071453883),
  (0xb25e5bd9, 2130706430),
  (0xb2de5bd9, 2130706430),
  (0xb326c4e3, 2130706428),
  (0xb38af968, 2130706427),
  (0xb3c2905f, 2130706424),
  (0xb3fa2756, 2130706422),
  (0xb54609d8, 2130706374),
  (0xb6e0f75e, 2130705914),
  (0xb6f78cca, 2130705862),
  (0xb7265631, 2130705666),
  (0xb7d077a2, 2130704511),
  (0xb7d171cd, 2130704502),
  (0xb8153d95, 2130703683),
  (0xb84783d4, 2130702757),
  (0xb921f763, 2130694500),
  (0xb9268731, 2130694163),
  (0xb956f8e3, 2130690596),
  (0xb9762d00, 2130688297),
  (0xba6597d7, 2130638832),
  (0xbaac4a50, 2130605027),
  (0xbac4c65c, 2130590640),
  (0xbaccf802, 2130585827),
  (0xbad8765e, 2130579078),
  (0xbc97c4e3, 2129305139),
  (0xbd0731c7, 2128250786),
  (0xbd6181f7, 2126711311),
  (0xbd72dae6, 2126424451),
  (0xbdca342d, 2123883144),
  (0xbf230886, 2094568984),
  (0xc126f431, 1547917717),
  (0xc187d13c, 1183111718)
-- END exp10fCellNear
]

/-- The words of the binary32 integers `1 … 10`, where `10^x` is a binary32. -/
def exp10fExact : List Nat :=
  [0x3f800000, 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000,
    0x41000000, 0x41100000, 0x41200000]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def exp10fCellB (x : ℝ) : ℝ := 1 / 2 ^ 49 * (10 : ℝ) ^ x

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`(-150·log10 2, 128·log10 2)` are exactly the words the tool enumerates. -/
def Exp10fCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 * Real.log 2 < val x * Real.log 10 →
    val x * Real.log 10 < 128 * Real.log 2 → 1 / 2 ^ 27 ≤ |val x| →
    exp10fExact.contains (ExecFloat.Binary.toNatBits x) = false →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < (10 : ℝ) ^ val x ∧ (10 : ℝ) ^ val x < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < (10 : ℝ) ^ val x - exp10fCellB (val x) ∧
        (10 : ℝ) ^ val x + exp10fCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_exp10f.c cell 1 49`. -/
axiom exp10f_cell : Exp10fCell exp10fCellNear

end Mathri.TMD
