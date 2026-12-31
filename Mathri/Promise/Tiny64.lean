/-
Extend the ordinary kernel of an AltDir64 down to the arguments where the answer is
the input or its neighbour. Both choices are made in the caller's rounding mode.
-/
module

public import Mathri.F64.TinyStep
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.F64
open Mathri.IR FloatLib.Floats

/-- Before the ordinary kernel, take one directed step if the argument is tiny. -/
def withTiny (b : BitVec 64) (out : Bool) (f : Fn1D) : Fn1D := ⟨f.name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word b)) false)
    (subStepIR out (.bits64 (v# 0)) (v# 0)) f.body⟩

theorem withTiny_runM (b : BitVec 64) (out : Bool) (f : Fn1D) (m : Mode) (x : Binary64) :
    (withTiny b out f).runM m x = if alt64Cond b x then subStepM m out x else f.runM m x := by
  unfold withTiny Fn1D.runM alt64Cond
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split
  · exact subStepIR_evalM _ _ _ _ _ _ rfl
  · rfl

end Mathri.F64
