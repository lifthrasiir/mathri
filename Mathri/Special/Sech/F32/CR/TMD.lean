/-
The axioms of `sechf`, `cschf` and `cothf`, `_cr` and `_in` (docs/sech.md): the table-maker's
dilemma on the 25-bit grid (binary32's values and their midpoints, `Mathri.F32.g25`), decided for
every binary32 of `[2^-13, 105)` (`sechf`), `[2^-26, 105)` (`cschf`) and `[2^-26, 9)` (`cothf`) by
`tools/tmd/tmd_sechf_cell.c` with MPFR.

For such an `x` and the function `F`, either `x` is listed with the cell `n` that holds `F x`, or the
cell of `F x` holds every real within `2^-50·F x` of it. A positive real in that cell rounds like
`F x` in every mode (`Mathri.F32.isRound_of_cell_signed`), and the kernels lie within `2^-50·F x` of
`F x`. `sech` is even, `csch` and `coth` are odd: the negative inputs use the cell of `|x|`. Off
these ranges the cell is proved (`Mathri.Special.Sech.F32.Kernel`).

Audit: each list between its markers is the tool's output, byte for byte, e.g.

    cc -O2 -o tmd_sechf_cell tools/tmd/tmd_sechf_cell.c -lmpfr -lgmp -lm -lpthread
    ./tmd_sechf_cell sech 50 | diff - <(sed -n '/^-- BEGIN sechfCellNear/,/^-- END sechfCellNear/p' Mathri/Special/Sech/F32/CR/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathri.Special.Sech.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 Mathri.Special.Sech FloatLib.Floats

/-- The statement of the axioms, for a function `F`, positive on `[lo, hi)`, and a list of near
inputs. The finite binary32 values in `[lo, hi)` are exactly the words the tool enumerates. -/
def RecipCell (F : ℝ → ℝ) (lo hi : ℝ) (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → lo ≤ val x → val x < hi →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < F (val x) ∧ F (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < F (val x) - 1 / 2 ^ 50 * F (val x) ∧
        F (val x) + 1 / 2 ^ 50 * F (val x) < g25 (n + 1)

/-- The inputs whose `sech x` lies within `2^-50·sech x` of the 25-bit grid, with its cell. -/
def sechfCellNear : List (Nat × Nat) := [
-- BEGIN sechfCellNear
  (0x39800000, 2130706431),
  (0x40cbffb5, 1992203198),
  (0x4236bd8c, 1041271385)
-- END sechfCellNear
]

/-- The inputs whose `csch x` lies within `2^-50·csch x` of the 25-bit grid, with its cell. -/
def cschfCellNear : List (Nat × Nat) := [
-- BEGIN cschfCellNear
  (0x32800000, 2566914047),
  (0x33000000, 2550136831),
  (0x33800000, 2533359615),
  (0x3407cc45, 2514655603),
  (0x340efa43, 2513067413),
  (0x34109909, 2512730823),
  (0x34186799, 2511209303),
  (0x341beaaf, 2510574513),
  (0x3420ddd1, 2509726926),
  (0x34224cf7, 2509491000),
  (0x3426449f, 2508859552),
  (0x342b8be1, 2508064734),
  (0x342d1367, 2507843496),
  (0x34e071f9, 2485386679),
  (0x3781e176, 2398656011),
  (0x37c80427, 2387060551),
  (0x3b3e7fb1, 2270692815),
  (0x3dd578cc, 2184344071),
  (0x3f1d3d28, 2139599361),
  (0x3ffa1888, 2099786558),
  (0x4236bd8c, 1041271385)
-- END cschfCellNear
]

/-- The inputs whose `coth x` lies within `2^-50·coth x` of the 25-bit grid, with its cell. -/
def cothfCellNear : List (Nat × Nat) := [
-- BEGIN cothfCellNear
  (0x32800000, 2566914048),
  (0x33000000, 2550136832),
  (0x33c100c1, 2522058560),
  (0x350ae8f1, 2480392617),
  (0x36fd778a, 2416086768),
  (0x3b0d62c4, 2278524633),
  (0x3b3dbece, 2270782437),
  (0x3d47c9b6, 2202552756),
  (0x3e7b93ce, 2164897913),
  (0x406dcbf9, 2130726325)
-- END cothfCellNear
]

/-- **The axiom of `sechf`**, decided by `tools/tmd/tmd_sechf_cell.c sech 50`. -/
axiom sechf_cell : RecipCell sechR (1 / 2 ^ 13) 105 sechfCellNear

/-- **The axiom of `cschf`**, decided by `tools/tmd/tmd_sechf_cell.c csch 50`. -/
axiom cschf_cell : RecipCell cschR (1 / 2 ^ 26) 105 cschfCellNear

/-- **The axiom of `cothf`**, decided by `tools/tmd/tmd_sechf_cell.c coth 50`. -/
axiom cothf_cell : RecipCell cothR (1 / 2 ^ 26) 9 cothfCellNear

end Mathri.TMD
