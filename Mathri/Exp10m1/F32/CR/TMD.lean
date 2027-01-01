/-
The axiom of `mathri_exp10m1f_cr` (docs/cellpoly.md, docs/exp10m1f.md): the table-maker's dilemma
on the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for every
binary32 input by `tools/tmd/tmd_exp10m1f_cell.c 49 51` with MPFR.

For a finite binary32 `x ≠ 0` with `-8 ≤ x < 0x1.344136p5` that is none of the integers `1 … 7`,
either `x` is listed in `exp10m1fCellNear` with the cell `n` that holds `|10^x - 1|`, or the cell of
`|10^x - 1|` holds every real within `b(x)` of it, `b(x) = 2^-51·|10^x - 1|` when `|x| < 2^-6` and
`2^-49·|10^x - 1|` otherwise. A real of the sign of `10^x - 1` whose magnitude lies in that cell
rounds like `10^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`), and the program's
kernel lies within `b(x)` of `10^x - 1`. At the integers `1 … 7`, `10^x - 1` is a binary32, which
the program returns exactly.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_exp10m1f_cell tools/tmd/tmd_exp10m1f_cell.c -lmpfr -lgmp -lpthread
    ./tmd_exp10m1f_cell 49 51 | diff - <(sed -n '/^-- BEGIN exp10m1fCellNear/,/^-- END exp10m1fCellNear/p' Mathri/Exp10m1/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `|10^x - 1|` lies within `exp10m1fCellB` of the 25-bit grid, with the cell of
`|10^x - 1|`. -/
def exp10m1fCellNear : List (Nat × Nat) := [
-- BEGIN exp10m1fCellNear
  (0x29b95ad8, 1420479387),
  (0x2bc988ae, 1490029705),
  (0x2c994b7b, 1516304755),
  (0x2f2fc918, 1603584729),
  (0x38bbccef, 1924167844),
  (0x4130c914, 2745244766),
  (0x417d7f60, 3012331530),
  (0x420b5f5d, 4071453883),
  (0xa59519de, 1280790878),
  (0xa61519de, 1297568094),
  (0xad04d061, 1529991363),
  (0xaea151a1, 1584624462),
  (0xaf19838c, 1600223884),
  (0xb05acf04, 1643631447),
  (0xb6fa215b, 1864366205),
  (0xb80edf5f, 1900607130),
  (0xbbfa8877, 2032003498),
  (0xbc7cf96d, 2048795014),
  (0xbd652191, 2079262513),
  (0xbd72dae6, 2080725488),
  (0xbdc2e771, 2090009557),
  (0xbf44e7df, 2124997080),
  (0xbf58acf7, 2125927171),
  (0xbfd7e54b, 2130016088),
  (0xc01310e8, 2130537448),
  (0xc078f389, 2130702107)
-- END exp10m1fCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def exp10m1fCellB (x : ℝ) : ℝ :=
  (if |x| < 1 / 64 then 1 / 2 ^ 51 else 1 / 2 ^ 49) * |(10 : ℝ) ^ x - 1|

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values `x ≠ 0` in
`[-8, 0x1.344136p5)` but `1 … 7` are exactly the words the tool enumerates. -/
def Exp10m1fCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → -8 ≤ val x → val x < 10100891 / 262144 → val x ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → n ≤ 7 → val x ≠ n) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |(10 : ℝ) ^ val x - 1| ∧ |(10 : ℝ) ^ val x - 1| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |(10 : ℝ) ^ val x - 1| - exp10m1fCellB (val x) ∧
        |(10 : ℝ) ^ val x - 1| + exp10m1fCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_exp10m1f_cell.c 49 51`. -/
axiom exp10m1f_cell : Exp10m1fCell exp10m1fCellNear

end Mathri.TMD
