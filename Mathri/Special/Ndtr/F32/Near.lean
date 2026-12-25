/-
The statement of the cell axioms of `ndtrf`, `expx2f`, `expmx2f` and `npdff` (`NearCell`): where a
real function's values on the binary32 inputs lie on the 25-bit grid (`Mathri.F32.g25`).
-/
module

public import Mathri.F32.Cell

@[expose] public section

namespace Mathri.Special.Ndtr

open FloatLib.Floats

/-- The statement of the cell axioms: for every finite binary32 `x` with `dom x`, either `x` is
listed in `near` (by its word) with the cell `n` of the 25-bit grid that holds `f x`, or the cell of
`f x` holds every real within `2^-M·f x` of it. -/
def NearCell (f : ℝ → ℝ) (dom : ℝ → Prop) (M : ℕ) (near : List (Nat × Nat)) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → dom (F32.val x) →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => F32.g25 n < f (F32.val x) ∧ f (F32.val x) < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < f (F32.val x) - 1 / 2 ^ M * f (F32.val x) ∧
        f (F32.val x) + 1 / 2 ^ M * f (F32.val x) < F32.g25 (n + 1)

end Mathri.Special.Ndtr
