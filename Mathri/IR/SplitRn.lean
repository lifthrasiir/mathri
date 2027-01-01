/-
One program in round-to-nearest and another in the other modes, as one without a rounding-mode guard: the SPMD
versions of a function are often fastest without tables in round-to-nearest, where the reduction is a sum, and on
the tables elsewhere. The mode is the same in every lane, so the choice is one branch.
-/
module

public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- `f` in round-to-nearest, `g` in the other modes. -/
def Fn1.splitRn (name : String) (f g : Fn1) : Fn1 := ⟨name, .ite (.expect .isRn true) f.body g.body⟩

theorem Fn1.splitRn_runM (name : String) (f g : Fn1) (m : Mode) :
    (Fn1.splitRn name f g).runM m = if m = .nearest then f.run else g.runM m := by
  funext x
  by_cases h : m = .nearest
  · rw [ite_eq_left h, ← f.runM_nearest]
    subst h; rfl
  · rw [ite_eq_right h]
    unfold Fn1.splitRn Fn1.runM
    simp only [Exp.evalM, h, decide_false, Bool.false_eq_true, ite_false]

end Mathri.IR
