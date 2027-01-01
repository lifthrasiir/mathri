/-
`atan2f` on the rows of `Mathri.Atan2.Row.cellFn`, in any rounding mode: NaN, or `atan2(y, x)` rounded
in the mode (`anyFn_spec`). Where its rounding test fails and outside its range it runs the program on the
arctangent core (`Mathri.Atan2.Any.crFn`), called as a cold function, which is NaN where it does not decide
either.
-/
module

public import Mathri.Atan2.Row.Cell32
public import Mathri.Atan2.F32.CR.Row.Rows
public import Mathri.Atan2.F32.AnyMode.CrFn
public import Mathri.Promise.Try

@[expose] public section

namespace Mathri.Atan2.F32.CR.Row.Any

open Mathri.IR Mathri.Atan2.Row FloatLib.Floats
open Mathri.Real (atan2R)

/-- The program of the caller's mode. -/
def anyFn (name : String) : Fn2 :=
  cellFn Data.K false (Mathri.Atan2.Any.crFn false false "mathri_atan2f_cr_core") "atan2f_any_slow" name

/-- **In every mode** NaN, or the rounding of `atan2(y, x)`. -/
theorem anyFn_spec (name : String) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN ((anyFn name).runM m y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (atan2R (F32.val y) (F32.val x)) ((anyFn name).runM m y x) := by
  rcases cellFn_cases m tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Mathri.Atan2.Any.crFn false false "mathri_atan2f_cr_core") "atan2f_any_slow" name y x with h | ⟨a, b, c, d, e, -⟩
  · unfold anyFn
    rw [h, Mathri.Atan2.Any.crFn_runM]
    exact Mathri.Atan2.Any.cr_spec false false m y x
  · rw [one_mul] at e
    exact .inr ⟨a, b, c, d, e⟩

/-- `mathri_atan2f_cr` outside round-to-nearest, with FMA. -/
def atan2fDir : TryDir where
  k := .f32x2
  func := "atan2f"
  F := .mk fun p : ℝ × ℝ => atan2R p.1 p.2
  dom p := p.1 ≠ 0 ∧ p.2 ≠ 0
  alt := anyFn "mathri_atan2f_cr_any"
  anyMode m _ d := by
    change ExecFloat.Binary.isNaN ((anyFn "mathri_atan2f_cr_any").runM m d.1 d.2) = true ∨ _
    refine (anyFn_spec _ m d.1 d.2).imp_right fun ⟨fy, fx, y0, x0, r⟩ => ⟨⟨fy, fx⟩, ⟨y0, x0⟩, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => atan2R p.1 p.2).out (F32.val d.1, F32.val d.2))
      ((anyFn "mathri_atan2f_cr_any").runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := "Mathri.Atan2.F32.CR.Row.Any.atan2fDir"

end Mathri.Atan2.F32.CR.Row.Any
