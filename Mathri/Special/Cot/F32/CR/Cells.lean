/-
What the axioms of the binary32 `cot`, `csc` and `sec` say of the quotient `F = N/D`
(`Mathri.Special.Cot.Kind`): the bound `ndB` of the programs' binary64 quotient and the cells of the 25-bit
grid (`RegCell`, `PoleCell`), and what a program takes from them (`Kind.Cells`).
-/
module

public import Mathri.Special.Cot.Kind
public import Mathri.Tan.F32.CR.TMD
public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats

/-- The bound of the binary64 quotient behind `F = N/D` at `x ≥ 2^-12`, for a kernel that computes
`N` and `D` with the error `h` of the reductions (`tanfH`), as `tanfB` for `tan`. -/
noncomputable def ndB (F D : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / 2 ^ 48 * |F x| + 2 * (tanfH x * (1 + |F x|) / |D x|)

/-- `v` lies strictly inside the cell `c` of the 25-bit grid: `v > 0` and the cell `c`, or `v < 0`
and `-v` in the cell `-c`. -/
def InCell (c : ℤ) (v : ℝ) : Prop :=
  (v < 0 ↔ c < 0) ∧ g25 c.natAbs < |v| ∧ |v| < g25 (c.natAbs + 1)

/-- The cell of `F x` on the 25-bit grid, for `x ≥ 2^-12`: the listed one, or one that holds every
real within `ndB` of `|F x|`. -/
def RegCell (F D : ℝ → ℝ) (near : List (Nat × Int)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 4096 ≤ val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some c => InCell c (F (val x))
    | none => ∃ n : ℕ, g25 n < |F (val x)| - ndB F D (val x) ∧
        |F (val x)| + ndB F D (val x) < g25 (n + 1)

/-- The cell of `F x` for `2^-128 < x < 2^-12`: the listed one, or one that holds
`[F x - a·F x, F x + b·F x]`. -/
def PoleCell (F : ℝ → ℝ) (a b : ℝ) (near : List (Nat × Int)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 128 < val x → val x < 1 / 4096 →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some c => InCell c (F (val x))
    | none => ∃ n : ℕ, g25 n < F (val x) - a * F (val x) ∧ F (val x) + b * F (val x) < g25 (n + 1)

end Mathri.TMD

namespace Mathri.Special.Cot

theorem ndB_abs (k : Kind) (x : ℝ) : Mathri.TMD.ndB k.F k.D |x| =
    1 / 2 ^ 48 * |k.F x| + 2 * (Mathri.TMD.tanfH |x| * (1 + |k.F x|) / |k.D x|) := by
  unfold Mathri.TMD.ndB; rw [k.abs_F_abs, k.abs_D_abs]

/-- The first word that the axiom of the kind covers: `sec` needs none below `2^-12`. -/
def Kind.first : Kind → ℕ
  | .sec => 0x39800000
  | _ => 0x00200001

/-- What the axiom of a family gives the program of the kind `k`, for its list of near inputs. -/
structure Kind.Cells (k : Kind) (near : List (Nat × Int)) : Prop where
  reg : Mathri.TMD.RegCell k.F k.D near
  pole : match k with
    | .cot => Mathri.TMD.PoleCell k.F (1 / 2 ^ 49) 0 near
    | .csc => Mathri.TMD.PoleCell k.F 0 (1 / 2 ^ 49) near
    | .sec => True
  first : near.all (fun p => decide (k.first ≤ p.1)) = true

end Mathri.Special.Cot
