/-
The statement of the table-maker's-dilemma axiom of the CellPoly `mathri_log1pf_cr`
(`Mathri.TMD.log1pf_cell` in `Mathri.Log1p.F32.CR.TMD`): on the 25-bit grid (binary32 values and
their midpoints, `Mathri.F32.g25`), for every binary32 `x > -1` with `|x| ≥ 2^-25`, either the word
of `x` is listed in `near` with the cell `n` that holds `|log(1 + x)|`, or the cell of
`|log(1 + x)|` holds every real within `3·2^-50·|log(1 + x)|` of it
(`Mathri.TMD.asinhfCellB`, the margin of the `asinhf` family). The key is the whole word: `log1p`
is not odd.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats

/-- The cells of `|log(1 + x)|`, as the axiom states them. -/
def Log1pfCell (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 25 ≤ |val x| → -1 < val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => g25 n < |Real.log (1 + val x)| ∧ |Real.log (1 + val x)| < g25 (n + 1)
    | none => ∃ n : ℕ, g25 n < |Real.log (1 + val x)| - asinhfCellB |Real.log (1 + val x)| ∧
        |Real.log (1 + val x)| + asinhfCellB |Real.log (1 + val x)| < g25 (n + 1)

end Mathri.TMD
