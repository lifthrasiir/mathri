/-
The axiom of `mathri_exp2f_cr` (docs/cellpoly.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every binary32 input by
`tools/tmd/tmd_exp2f.c cell 1 49` with MPFR.

For a finite binary32 `x` with `-150 < x < 128`, `2^-26 ≤ |x|` and `x` not an integer, either `x`
is listed in `exp2fCellNear` with the cell `n` that holds `2^x`, or the cell of `2^x` holds every
real within `b(x) = 2^-49·2^x` of it. A real in the cell of `2^x` rounds like `2^x` in every mode
(`Mathri.F32.roundAt_cell`), and the program's result lies within `b(x)` of `2^x` for the inputs
that are not listed. The other inputs need no axiom: `2^x` is exact at an integer `x`, and the
program has its own branch for `|x| < 2^-26`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_exp2f tools/tmd/tmd_exp2f.c -lmpfr -lgmp -lpthread
    ./tmd_exp2f cell 1 49 | diff - <(sed -n '/^-- BEGIN exp2fCellNear/,/^-- END exp2fCellNear/p' Mathri/Exp2/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `2^x` lies within `exp2fCellB` of the 25-bit grid, with the cell of `2^x`. -/
def exp2fCellNear : List (Nat × Nat) := [
-- BEGIN exp2fCellNear
  (0x33b8aa3b, 2130706433),
  (0x36879cf7, 2130706479),
  (0x37ccdc68, 2130706716),
  (0x38ebdf17, 2130707740),
  (0x39af899f, 2130710326),
  (0x3a07857c, 2130712444),
  (0x3ad9be7c, 2130725762),
  (0x3b429d37, 2130741001),
  (0x3c02a9ad, 2130799430),
  (0x3ca66e26, 2130944361),
  (0x3dc9abe2, 2131891561),
  (0x3e0c0ac1, 2132374641),
  (0x3ea7097a, 2134963570),
  (0xb338aa3b, 2130706431),
  (0xb338aa3c, 2130706430),
  (0xb438aa3c, 2130706427),
  (0xb466d4cb, 2130706427),
  (0xb4fdea14, 2130706421),
  (0xb50a7fae, 2130706419),
  (0xb5160a52, 2130706418),
  (0xb52194f6, 2130706417),
  (0xb52d1f9a, 2130706416),
  (0xb63b8cf0, 2130706366),
  (0xb6a477af, 2130706318),
  (0xb8acad70, 2130704516),
  (0xb8bbd3a2, 2130704348),
  (0xb8d3d026, 2130704082),
  (0xba6dd955, 2130685335),
  (0xbae36f38, 2130666099),
  (0xbaec2b40, 2130664551),
  (0xbc768e1a, 2130358249),
  (0xbcaf4d02, 2130212402),
  (0xbcf3a937, 2130021729),
  (0xbd5fbec4, 2129459700),
  (0xbdd8f74c, 2128330746),
  (0xbe1f29de, 2127279275),
  (0xbf2c7b43, 2118186354)
-- END exp2fCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def exp2fCellB (x : ℝ) : ℝ := 1 / 2 ^ 49 * (2 : ℝ) ^ x

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values in
`(-150, 128)` are exactly the words the tool enumerates. -/
def Exp2fCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -150 < val x → val x < 128 → 1 / 2 ^ 26 ≤ |val x| →
    (∀ k : ℤ, val x ≠ k) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < (2 : ℝ) ^ val x ∧ (2 : ℝ) ^ val x < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < (2 : ℝ) ^ val x - exp2fCellB (val x) ∧
        (2 : ℝ) ^ val x + exp2fCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_exp2f.c cell 1 49`. Its statement is also proved, in the
kernel, by `Mathri.TMD.exp2f_cell_proved` (`Mathri.Exp2.F32.CR.TMDProof`, in the optional target
`MathriTMD`). -/
axiom exp2f_cell : Exp2fCell exp2fCellNear

end Mathri.TMD
