/-
The axioms of the CellPoly `mathri_atanf_cr`, `mathri_asinf_cr` and `mathri_acosf_cr` (docs/atanf.md,
"CellPoly"): the table-maker's dilemma on the 25-bit grid (binary32's values and their midpoints,
`Mathri.F32.g25`), decided with MPFR by `tools/tmd/tmd_atanf_cell.c`: `atanf_cell` for every binary32
`x ≥ 2^-12` with the margin `2^-50` (`atanf 1 50`), `asinf_cell` for `2^-12 ≤ x < 1` and
`acosf_cell` for `0 < |x| < 1` with the margin `2^-49` (`asinf 1 49`, `acosf 1 49`).

For a finite binary32 `x ≥ 2^-12`, either `x` is listed in `atanfCellNear` with the cell `n` that
holds `arctan x`, or the cell of `arctan x` holds every real within `b(x) = 2^-50·arctan x` of it.
A real in the cell of `arctan x` rounds like `arctan x` in every mode (`Mathri.F32.roundAt_cell`).
The arctangent is odd, so the negative inputs need no list of their own, and the program has its
own branch for `|x| < 2^-12`.

Audit: the list between the markers is the tool's output, byte for byte,

    cc -O2 -o tmd_atanf_cell tools/tmd/tmd_atanf_cell.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atanf_cell atanf 1 50 | diff - <(sed -n '/^-- BEGIN atanfCellNear/,/^-- END atanfCellNear/p' Mathri/Atan/F32/CR/CellPoly/TMD.lean)
    ./tmd_atanf_cell asinf 1 49 | diff - <(sed -n '/^-- BEGIN asinfCellNear/,/^-- END asinfCellNear/p' Mathri/Atan/F32/CR/CellPoly/TMD.lean)
    ./tmd_atanf_cell acosf 1 49 | diff - <(sed -n '/^-- BEGIN acosfCellNear/,/^-- END acosfCellNear/p' Mathri/Atan/F32/CR/CellPoly/TMD.lean)
-/
module

public import Mathri.F32.Cell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs whose `arctan x` lies within `atanfCellB` of the 25-bit grid, with the cell of
`arctan x`. -/
def atanfCellNear : List (Nat × Nat) := [
-- BEGIN atanfCellNear
  (0x39e89769, 1943088847),
  (0x3a27ba3b, 1951364211),
  (0x3a7a8d34, 1962220126),
  (0x3aac434b, 1968735880),
  (0x3ad637fa, 1974235099),
  (0x3b7c1bc9, 1995978479),
  (0x3d46d55a, 2056084185),
  (0x3d8d6b23, 2065326981),
  (0x3ee06db1, 2108098305),
  (0x3f49da86, 2119555741),
  (0x3feefcfb, 2132033220),
  (0x3ffe2ec1, 2132456176),
  (0x40357f1d, 2134595154),
  (0x44b7aeb6, 2140271388),
  (0x4554094a, 2140277859),
  (0x45cc6129, 2140280239),
  (0x46d9fe3e, 2140282204),
  (0x47b8d9fa, 2140282627),
  (0x48b90f72, 2140282760),
  (0x49dd01fa, 2140282795),
  (0x4a2367a3, 2140282798),
  (0x4c700517, 2140282804),
  (0x4c700518, 2140282805)
-- END atanfCellNear
]

/-- The half-width of the interval that the axiom places in one cell. -/
noncomputable def atanfCellB (x : ℝ) : ℝ := 1 / 2 ^ 50 * Real.arctan x

/-- The statement of the axiom, for a list of near inputs. The finite binary32 values from
`2^-12` up are exactly the words the tool enumerates. -/
def AtanfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arctan (val x) ∧ Real.arctan (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arctan (val x) - atanfCellB (val x) ∧
        Real.arctan (val x) + atanfCellB (val x) < g25 (n + 1)

/-- **The axiom**, decided by `tools/tmd/tmd_atanf_cell.c atanf 1 50`. -/
axiom atanf_cell : AtanfCell atanfCellNear

/-- The inputs whose `arcsin x` lies within `asinfCellB` of the 25-bit grid, with the cell of
`arcsin x`. -/
def asinfCellNear : List (Nat × Nat) := [
-- BEGIN asinfCellNear
  (0x39e89768, 1943088849),
  (0x3afa8d28, 1978997347),
  (0x3b5637dc, 1991012329),
  (0x3d07959c, 2047817702),
  (0x3d09bf86, 2048101465),
  (0x3d17817c, 2049905834),
  (0x3d370db8, 2054044329),
  (0x3de5fa1e, 2077027612),
  (0x3eb7f139, 2105035764),
  (0x3f083a1a, 2115980132),
  (0x3f2ab445, 2121644194),
  (0x3f7741b6, 2135885396)
-- END asinfCellNear
]

/-- The half-width for `asinf`: `2^-49·arcsin x` (its program's `t` is inexact, so the margin is
twice that of `atanf`). -/
noncomputable def asinfCellB (x : ℝ) : ℝ := 1 / 2 ^ 49 * Real.arcsin x

/-- The statement of the axiom of `asinf`: the finite binary32 values in `[2^-12, 1)`, which the
tool enumerates (`tmd_atanf_cell asinf 1 49`); `arcsin` is odd. -/
def AsinfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ val x → val x < 1 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arcsin (val x) ∧ Real.arcsin (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arcsin (val x) - asinfCellB (val x) ∧
        Real.arcsin (val x) + asinfCellB (val x) < g25 (n + 1)

/-- **The axiom of `asinf`**, decided by `tools/tmd/tmd_atanf_cell.c asinf 1 49`. -/
axiom asinf_cell : AsinfCell asinfCellNear

/-- The inputs whose `arccos x` lies within `acosfCellB` of the 25-bit grid, with the cell of
`arccos x` (keyed on the word of `x`: `arccos` is not odd). -/
def acosfCellNear : List (Nat × Nat) := [
-- BEGIN acosfCellNear
  (0x328885a2, 2140282805),
  (0x328885a3, 2140282805),
  (0x328885a4, 2140282804),
  (0x33a22169, 2140282803),
  (0x39825a22, 2140278634),
  (0x39826222, 2140278633),
  (0x39826a22, 2140278631),
  (0x3a6a490f, 2140267811),
  (0x3af67e7f, 2140251253),
  (0x3b07073e, 2140248238),
  (0x3b4e172e, 2140230045),
  (0x3b7d281b, 2140217997),
  (0x3bc1dfd8, 2140183540),
  (0x3c7f8a2a, 2140021122),
  (0x3c8a2f9b, 2139999787),
  (0x3ca68279, 2139941769),
  (0x3cb2594d, 2139917517),
  (0x3db6ec75, 2138782294),
  (0x3e581d22, 2136715170),
  (0xb33bbd2e, 2140282805),
  (0xb33bbd2f, 2140282806),
  (0xb3ddde97, 2140282806),
  (0xba35daee, 2140294443),
  (0xba66deed, 2140297580),
  (0xba9d5f75, 2140302949),
  (0xbb830047, 2140349878),
  (0xbb8f3240, 2140356121),
  (0xbc406ccd, 2140479852),
  (0xbc8e5782, 2140574335),
  (0xbc97fb5c, 2140594082),
  (0xbca13ead, 2140613055),
  (0xbd56bd25, 2141162778),
  (0xbe668cd1, 2144092801),
  (0xbe6dff37, 2144218134),
  (0xbe747069, 2144326739),
  (0xbeebd043, 2147898358)
-- END acosfCellNear
]

/-- The half-width for `acosf`: `2^-49·arccos x`. -/
noncomputable def acosfCellB (x : ℝ) : ℝ := 1 / 2 ^ 49 * Real.arccos x

/-- The statement of the axiom of `acosf`: the finite binary32 values with `0 < |x| < 1`, both
signs, which the tool enumerates (`tmd_atanf_cell acosf 1 49`). -/
def AcosfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → val x ≠ 0 → |val x| < 1 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < Real.arccos (val x) ∧ Real.arccos (val x) < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < Real.arccos (val x) - acosfCellB (val x) ∧
        Real.arccos (val x) + acosfCellB (val x) < g25 (n + 1)

/-- **The axiom of `acosf`**, decided by `tools/tmd/tmd_atanf_cell.c acosf 1 49`. -/
axiom acosf_cell : AcosfCell acosfCellNear

end Mathri.TMD
