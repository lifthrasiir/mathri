/-
The axiom of `mathri_erfcxf_cr` (docs/erfcxf.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every finite binary32
`x > -0x1.2c3cbep+3` with `|x| ≥ 2^-26` by `tools/tmd/tmd_erfcxf_cell.c 49` with MPFR: 1536564831 inputs.

For such an `x`, either `x` is listed in `erfcxfCellNear` (by its word, with its sign) with the cell
`n` that holds `erfcx x`, or the cell of `erfcx x` holds every real within `2^-49·erfcx x` of it. A
positive real in that cell rounds like `erfcx x` in every mode (`Mathri.CellPoly.isRound_of_cell`),
and the program's kernel lies within `2^-49·erfcx x` of `erfcx x`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_erfcxf_cell tools/tmd/tmd_erfcxf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_erfcxf_cell 49 | diff - <(sed -n '/^-- BEGIN erfcxfCellNear/,/^-- END erfcxfCellNear/p' Mathri/Special/Erfcx/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import FloatLib.Numerics.SpecialFunctions.Erfcx

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `erfcx x` lies within `2^-49·erfcx x` of the 25-bit grid, with the cell of
`erfcx x`. -/
def erfcxfCellNear : List (Nat × Nat) := [
-- BEGIN erfcxfCellNear
  (0x32e2dfc5, 2130706430),
  (0x3362dfc5, 2130706430),
  (0x33aa27d4, 2130706429),
  (0x33e2dfc6, 2130706427),
  (0x340dcbdc, 2130706426),
  (0x342a27d5, 2130706425),
  (0x348dcbdd, 2130706422),
  (0x352310db, 2130706409),
  (0x36e74e80, 2130706171),
  (0x37ebbe03, 2130705368),
  (0x37ec682d, 2130705364),
  (0x393af7d1, 2130699681),
  (0x3a1ffebd, 2130683336),
  (0x3b1ec147, 2130614911),
  (0x3b49ed17, 2130590091),
  (0x3ba5416a, 2130516335),
  (0x3d348758, 2129100764),
  (0x3d86a4a2, 2128355395),
  (0x3da08b9a, 2127933016),
  (0x3dd29ea9, 2127141824),
  (0x3e723653, 2123339909),
  (0x3f6e866b, 2110371021),
  (0x3f8fce4e, 2106953881),
  (0x3fba1125, 2102476188),
  (0x40794574, 2082453635),
  (0x40b29efe, 2073536426),
  (0x410e9786, 2063709113),
  (0x419972ac, 2044806206),
  (0x430d9c0d, 1996822728),
  (0x43e3767a, 1967463132),
  (0x449d085b, 1943464679),
  (0x456a2f8f, 1916519881),
  (0x4751ab5b, 1851830802),
  (0x47e4ef84, 1833108388),
  (0x481e2491, 1825807519),
  (0x491f8803, 1791986368),
  (0x49270482, 1790624689),
  (0x49d2b0b7, 1767832717),
  (0x4a0f5f27, 1761731819),
  (0x4a1d88b1, 1758817102),
  (0x4a3e79ee, 1753496581),
  (0x4a4ecf8b, 1751487002),
  (0xb362dfc4, 2130706433),
  (0xb3e2dfc3, 2130706433),
  (0xb4e2dfbf, 2130706440),
  (0xb57f3baf, 2130706449),
  (0xb5b855c1, 2130706458),
  (0xb5e9f6ab, 2130706464),
  (0xb606b4cd, 2130706470),
  (0xb662df98, 2130706495),
  (0xb6887a7c, 2130706509),
  (0xb780804c, 2130706721),
  (0xb7be1784, 2130706860),
  (0xb866a11b, 2130707473),
  (0xb920fe94, 2130709339),
  (0xb9ea9746, 2130714905),
  (0xba408bbe, 2130720345),
  (0xbbbcbae4, 2130816025),
  (0xbd211c1e, 2131477800),
  (0xbd634f44, 2131810929),
  (0xbe879cfa, 2137181217),
  (0xbe925671, 2137849837),
  (0xbed59b7e, 2142777844),
  (0xbfb5a1a3, 2194972238),
  (0xc066e302, 2461433434),
  (0xc0fc61fc, 3651931114)
-- END erfcxfCellNear
]

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values above
`-0x1.2c3cbep+3` with `|x| ≥ 2^-26` are exactly the words the tool enumerates. -/
def ErfcxfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 26 ≤ |val x| → -(9838175 / 1048576) < val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < FloatLib.Numerics.erfcx (val x) ∧
        FloatLib.Numerics.erfcx (val x) < g25 (n + 1)
    | none => ∃ n : ℕ,
        g25 n < FloatLib.Numerics.erfcx (val x) - 1 / 2 ^ 49 * FloatLib.Numerics.erfcx (val x) ∧
        FloatLib.Numerics.erfcx (val x) + 1 / 2 ^ 49 * FloatLib.Numerics.erfcx (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_erfcxf_cell.c 49`. -/
axiom erfcxf_cell : ErfcxfCell erfcxfCellNear

end Mathri.TMD
