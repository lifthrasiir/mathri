/-
`mathri_atan2f_in` with FMA outside round-to-nearest (docs/atan2f.md, "Interval version"): the rows of
`mathri_atan2f_cr` in the caller's mode (`Mathri.Atan2.Row.inAnyFn`), whose ends are right in every mode or NaN;
there the program of round-to-nearest takes the arguments (`Mathri.TryIn`).
-/
module

public import Mathri.Atan2.Row.In32M
public import Mathri.Atan2.F32.CR.Row.Rows
public import Mathri.Promise.TryIn
public import Mathri.Atan2.Promise
import Mathri.Atan2.F32.CR.Row.Spec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Atan2.F32.IN.RowAny

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row FloatLib.Floats

/-- The `TryIn` of `mathri_atan2f_in` with FMA. -/
def atan2fTryIn : TryIn where
  F := atan2fIn
  onRun := Atan2Spec32In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn2I.runM_nearest f
    change Atan2Spec32In f.run ↔ Atan2Spec32In (f.runM .nearest)
    rw [e]
  fn := inAnyFn CR.Row.Data.K false "mathri_atan2f_in"
  anyMode m f hf := by
    change Atan2Spec32In (fun y x =>
      if ExecFloat.Binary.isNaN ((inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x).1
      then f y x else (inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x)
    have spec : ∀ y x : Binary32,
        ExecFloat.Binary.isNaN ((inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x).1 = true ∨
          F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
            F32.EnclX ((inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x).1
              ((inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x).2
              (Mathri.Real.atan2R (F32.val y) (F32.val x)) := by
      intro y x
      refine (inAnyFn_moved m CR.Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel) false
        "mathri_atan2f_in" y x).imp_right ?_
      rintro ⟨a, b, c, d, y', x', ⟨e1, e2⟩ | ⟨e, -⟩, r⟩
      · rw [e1, e2, one_mul] at r; exact ⟨a, b, c, d, r⟩
      · exact Bool.noConfusion e
    have key : ∀ y x : Binary32,
        ¬(F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0) →
        (if ExecFloat.Binary.isNaN ((inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x).1
          then f y x else (inAnyFn CR.Row.Data.K false "mathri_atan2f_in").runM m y x) = f y x := by
      intro y x c
      rcases spec y x with n | s
      · exact ite_eq_left n
      · exact (c ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩).elim
    have nf : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬F32.Fin32 z := fun z hz f =>
      Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hz)
    have inff : ∀ z : Binary32, ExecFloat.Binary.isFinite z = false → ¬F32.Fin32 z :=
      fun z hz f => Bool.false_ne_true (hz.symm.trans f)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
    refine ⟨fun y x hy hx y0 x0 => ?_, fun y x c => ?_, fun y x a b c => ?_,
      fun y x a b c d => ?_, fun y x a b c => ?_, fun y x a b => ?_⟩
    · dsimp only
      split_ifs with n
      · exact h1 y x hy hx y0 x0
      · exact ((spec y x).resolve_left n).2.2.2.2
    · dsimp only
      rw [key y x fun d => c.elim (fun n => nf y n d.1) fun n => nf x n d.2.1]
      exact h2 y x c
    · dsimp only
      rw [key y x fun d => d.2.2.1 b]; exact h3 y x a b c
    · dsimp only
      rw [key y x fun e => e.2.2.2 d]; exact h4 y x a b c d
    · dsimp only
      rw [key y x fun d => inff x c.1 d.2.1]; exact h5 y x a b c
    · dsimp only
      rw [key y x fun d => inff y a.1 d.1]; exact h6 y x a b
  theorem_ := "Mathri.Atan2.F32.IN.RowAny.atan2fTryIn"

end Mathri.Atan2.F32.IN.RowAny
