/-
The real polynomial and the rounding constants of the CellPoly programs of `sinf` and `cosf`
(docs/cellpoly.md): `P(S) = Σ ck·S^k` (`scpHornR`, by Horner's rule as a real expression), `2u`
(`scpE`), `2·2^-200 ≥ 2η` (`scpEta2`) and the error `eS` of `S̃ = rnd(u·u)` (`scpES`). Every
rounding in any mode is within `2u·|z| + 2η` of its argument `z` (`Mathri.F64.roundAtM_err`). The
program evaluates `P` by Estrin's scheme (`Mathri.Sin.F32.CR.CellPoly.Est`).
-/
module

public import Mathri.F64.Mode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The real polynomial `Σ ck·S^k` by Horner's scheme. -/
noncomputable def scpHornR (S : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + S * scpHornR S cs

/-- `2u`, the relative error of one rounding in any mode. -/
def scpE : ℚ := 1 / 2 ^ 52

/-- Twice the bound `2^-200` on `η`. -/
def scpEta2 : ℚ := 2 / 2 ^ 200

/-- The error of `S̃ = rnd(u·u)` against `S = u² ≤ s1`. -/
def scpES (s1 : ℚ) : ℚ := scpE * s1 + scpEta2

theorem two_u : 2 * u = ((scpE : ℚ) : ℝ) := by
  rw [scpE, u_eq]; push_cast; norm_num

theorem two_eta : 2 * η ≤ ((scpEta2 : ℚ) : ℝ) := by
  have := η_le; rw [scpEta2]; push_cast; linarith only [this]

end Mathri.Sin
