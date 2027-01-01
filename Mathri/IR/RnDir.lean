/-
A program of two whole programs: `fast` in round-to-nearest, `dir` in the other rounding modes (`Fn1.rnDir`), both in
the function itself. `Fn1.fastRn` (`Mathri.IR.Cold`) calls a cold function for the second.
-/
module

public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- `fast` in round-to-nearest, `dir` in the other modes. -/
def Fn1.rnDir (name : String) (fast dir : Exp [.f32] .f32) : Fn1 := ⟨name, .ite (.expect .isRn true) fast dir⟩

variable (name : String) (fast dir : Exp [.f32] .f32)

theorem Fn1.rnDir_nearest : (Fn1.rnDir name fast dir).runM .nearest = (⟨name, fast⟩ : Fn1).run :=
  funext fun x => ((Fn1.rnDir name fast dir).runM_nearest x).trans rfl

theorem Fn1.rnDir_runM {m : Mode} (hm : m ≠ .nearest) :
    (Fn1.rnDir name fast dir).runM m = (⟨name, dir⟩ : Fn1).runM m :=
  funext fun x => by simp only [Fn1.runM, Fn1.rnDir, Exp.evalM, hm, decide_false]; rfl

end Mathri.IR
