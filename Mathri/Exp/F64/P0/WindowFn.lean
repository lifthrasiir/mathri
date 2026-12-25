/-
The program of `p0` of the binary64 `exp` and `exp10` (`Mathri.Exp.pnEFn` with the tail and degree 4), whose
fast path also leaves the `x` below `2^-54` to the program for the rest (`Mathri.Exp2.pnShellWF`).
-/
module

public import Mathri.Exp.F64.PnFn

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)

/-- The program of `p0`, where the word of `|x|` is below `hi` and from that of `2^-54` up. -/
def pnEWFn (hi : BitVec 64) (f e : Bool) (V : PnWords) (T : List (BitVec 64)) (slow : Fn1D)
    (name : String) : Fn1D :=
  ⟨name, pnShellWIR hi (pnEIR f e true true V T (pnYIR f)) slow.body⟩

theorem pnEWFn_run (hi : BitVec 64) (f e : Bool) (V : PnWords) {T : List (BitVec 64)} (hT : T.length = 1024)
    (slow : Fn1D) (name : String) (x : Binary64) :
    (pnEWFn hi f e V T slow name).run x = pnShellWF hi (pnEF f e true true V T) slow.run x := by
  cases f <;> cases e <;>
  · unfold pnEWFn pnShellWIR pnEIR pnTailIR pnLIR pnTrIR pnEndIR pnYIR pnShellWF Fn1D.run Exp.eval
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    rw [pn_idx hT]
    rw [pn_idx1 hT]
    rfl

end Mathri.Exp
