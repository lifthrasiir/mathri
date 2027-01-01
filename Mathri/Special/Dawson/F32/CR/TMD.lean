/-
The axiom of `mathri_dawsonf_cr` (docs/dawsonf.md): the table-maker's dilemma on the 25-bit grid
(binary32's values and their midpoints, `Mathri.F32.g25`), decided for every finite binary32
`x ≥ 2^-13` but the powers of two from `2^24` on by `tools/tmd/tmd_dawsonf_cell.c 49` with MPFR:
1182793728 inputs. (At those powers `F(x)` lies above the grid point `1/(2x)` by less than any fixed
margin; `Mathri.Special.Dawson.cell_pow` settles them.)

For such an `x`, either `x` is listed in `dawsonfCellNear` (by its word) with the cell `n` that holds
`F(x)`, or the cell of `F(x)` holds every real within `2^-49·F(x)` of it. A positive real in that cell
rounds like `F(x)` in every mode (`Mathri.CellPoly.isRound_of_cell`), and the program's kernel lies
within `2^-49·F(x)` of `F(x)`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_dawsonf_cell tools/tmd/tmd_dawsonf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_dawsonf_cell 49 | diff - <(sed -n '/^-- BEGIN dawsonfCellNear/,/^-- END dawsonfCellNear/p' Mathri/Special/Dawson/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Dawson.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Mathri.Special.Dawson

/-- The inputs whose `F(x)` lies within `2^-49·F(x)` of the 25-bit grid, with the cell of `F(x)`. -/
def dawsonfCellNear : List (Nat × Nat) := [
-- BEGIN dawsonfCellNear
  (0x39d352c7, 1940301194),
  (0x3a7a8d33, 1962220114),
  (0x3a88b9a0, 1964077874),
  (0x3ac37de2, 1971780510),
  (0x3ad7a328, 1974421020),
  (0x3b024ac8, 1980011875),
  (0x3b50b93e, 1990291906),
  (0x3be836bc, 2010147196),
  (0x3c249d59, 2018063621),
  (0x3c635eba, 2026286722),
  (0x3c66d2df, 2026739226),
  (0x3c7c5754, 2029558330),
  (0x3d67ac02, 2060344156),
  (0x3e25376e, 2084880892),
  (0x3eb76414, 2102458000),
  (0x3eb96fa7, 2102662229),
  (0x3f365150, 2114394729),
  (0x4057bae2, 2084538608),
  (0x413346cb, 2054096929),
  (0x414bad43, 2051195981),
  (0x417f799e, 2046887990),
  (0x4306f206, 1994762590),
  (0x4367ad8a, 1981472973),
  (0x4618e832, 1890359729),
  (0x4900f818, 1794909973),
  (0x490f9623, 1791519740),
  (0x49910cf9, 1774440579),
  (0x4b4100c1, 1716752192)
-- END dawsonfCellNear
]

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values from `2^-13` on,
without the powers of two from `2^24` on, are exactly the words the tool enumerates. -/
def DawsonfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 13 ≤ val x →
    ¬ (0x4b800000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 23 = 0) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < dawsonR (val x) ∧ dawsonR (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < dawsonR (val x) - 1 / 2 ^ 49 * dawsonR (val x) ∧
        dawsonR (val x) + 1 / 2 ^ 49 * dawsonR (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_dawsonf_cell.c 49`. -/
axiom dawsonf_cell : DawsonfCell dawsonfCellNear

end Mathri.TMD
