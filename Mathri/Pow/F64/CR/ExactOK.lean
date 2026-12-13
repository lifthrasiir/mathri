/-
The exact path of the correctly rounded binary64 `pow`, as a program: where it does not fail, it
returns the correctly rounded `x^y` (`px_ex`), the hypothesis `pcAc_ok` takes.
-/
module

public import Mathri.Pow.F64.CR.ExactEval
public import Mathri.Pow.F64.CR.ExactSound
public import Mathri.Pow.F64.CR.FnEval

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The exact path is correctly rounded where it does not fail.** -/
theorem px_ex (pool : ℕ → Binary32) (ax : BitVec 64) (y : Binary64) (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hf : pcExFails pool pxIR ax y = false) :
    RN64 (ofW64 (pcExF pool pxIR ax y)) (val (ofW64 ax) ^ val y) := by
  have hok : pxOK ax y = true := by
    have h := pxIR_fails pool ax y
    rw [pcExFails] at hf
    rw [hf] at h
    generalize pxOK ax y = b at h ⊢
    cases b
    · exact absurd h (by decide)
    · rfl
  rw [pcExF, pxIR_eval pool ax y hok]
  exact px_sound hx hpos fy hok

end Mathri.Pow
