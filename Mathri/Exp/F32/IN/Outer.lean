/-
What `expf_in` runs outside the range of its fast path: the ends of a tiny `x` and a huge one by selects
(`Mathri.Exp2.expOuter32_or`), else the earlier program.
-/
module

public import Mathri.Exp.Spec
public import Mathri.Exp2.F32.IN.Outer
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F32 Mathri.Exp2 FloatLib.Floats

/-- The words of `2^-24` and `104`. -/
def wOutE : ℕ := 0x33800000
def wOutBE : ℕ := 0x42d00000

/-- `expf_in` outside the fast path. -/
def expOuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn expOuter32 wOutE wOutBE mid slow slowName name

/-- **`expOuterFn` encloses strictly in each mode** in which the slow path does. -/
theorem expOuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : ExpSpec32In (slow.runM m)) (slowName name : String) :
    ExpSpec32In ((expOuterFn mid slow slowName name).runM m) := by
  have key := expOuter32_or (S := wOutE) (B := wOutBE) (by decide) (by decide) (by decide) one_pos
    (by unfold wordAbs32 wOutE; norm_num) (by unfold wordAbs32 wOutBE; norm_num) mid slow slowName name m
  simp only [mul_one] at key
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow (x : Binary32) (h : ¬ Fin32 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hslow _ (by decide)).trans hinf, (hslow _ (by decide)).trans hninf⟩
  · exact (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (hin x hx)) (·.2.2)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (nan_not_fin hx))).mpr (hnan x hx)

end Mathri.Exp
