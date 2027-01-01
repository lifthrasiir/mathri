/-
The axiom of `mathri_erfcf_cr` (docs/erfcf.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32
`-0x1.f64p1 < x < 0x1.42p3` with `|x| ≥ 2^-26` by `tools/tmd/tmd_erfcf_cell.c 49` with MPFR.

For a finite binary32 `x` with `-0x1.f64p1 < x < 0x1.42p3` and `|x| ≥ 2^-26`, either `x` is listed in
`erfcfCellNear` (by its word, with its sign) with the cell `n` that holds `erfc x`, or the cell of
`erfc x` holds every real within `2^-49·erfc x` of it. A positive real in that cell rounds like
`erfc x` in every mode (`Mathri.F32.isRound_of_cell_signed`), and the program's kernel lies within
`2^-49·erfc x` of `erfc x`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_erfcf_cell tools/tmd/tmd_erfcf_cell.c -lmpfr -lgmp -lpthread
    ./tmd_erfcf_cell 49 | diff - <(sed -n '/^-- BEGIN erfcfCellNear/,/^-- END erfcfCellNear/p' Mathri/Erfc/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `erfc x` lies within `2^-49·erfc x` of the 25-bit grid, with the cell of
`erfc x`. -/
def erfcfCellNear : List (Nat × Nat) := [
-- BEGIN erfcfCellNear
  (0x32e2dfc4, 2130706431),
  (0x32e2dfc5, 2130706430),
  (0x344683cc, 2130706424),
  (0x34c683cc, 2130706417),
  (0x3514e2d9, 2130706410),
  (0x354683cc, 2130706403),
  (0x357824bf, 2130706396),
  (0x3594e2d9, 2130706389),
  (0x36bafe6f, 2130706221),
  (0x36ec9f62, 2130706164),
  (0x376c9f62, 2130705898),
  (0x37ca4803, 2130705518),
  (0x38707ff5, 2130704261),
  (0x3a32a868, 2130680627),
  (0x3a4d1b2f, 2130676808),
  (0x3a73ad88, 2130671237),
  (0x3b6c9b37, 2130569738),
  (0x3c7f4cfe, 2130116499),
  (0x3c86e8ba, 2130082960),
  (0x3ce492e9, 2129650273),
  (0x3cfa05d7, 2129551225),
  (0x3d406297, 2128929392),
  (0x3e05c13f, 2125788864),
  (0x3f659229, 2091074911),
  (0x3ff28dc8, 2011344571),
  (0x400df51a, 1975496153),
  (0xb4c683cc, 2130706439),
  (0xb54683cc, 2130706446),
  (0xb594e2d9, 2130706453),
  (0xb76c9f62, 2130706698),
  (0xba32a868, 2130719334),
  (0xba4d1b2f, 2130721243),
  (0xbb6c9b37, 2130774778),
  (0xbc7f4cfe, 2131001398),
  (0xbc86e8ba, 2131018167),
  (0xbce492e9, 2131234511),
  (0xbd406297, 2131594951),
  (0xbde0b0ca, 2132775097),
  (0xbf659229, 2144048980),
  (0xbf857a68, 2145130095)
-- END erfcfCellNear
]

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`(-0x1.f64p1, 0x1.42p3)` with `|x| ≥ 2^-26` are exactly the words the tool enumerates. -/
def ErfcfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 26 ≤ |val x| → -(2009 / 512) < val x → val x < 161 / 16 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < FloatLib.Numerics.erfc (val x) ∧ FloatLib.Numerics.erfc (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < FloatLib.Numerics.erfc (val x) - 1 / 2 ^ 49 * FloatLib.Numerics.erfc (val x) ∧
        FloatLib.Numerics.erfc (val x) + 1 / 2 ^ 49 * FloatLib.Numerics.erfc (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_erfcf_cell.c 49`. -/
axiom erfcf_cell : ErfcfCell erfcfCellNear

end Mathri.TMD
