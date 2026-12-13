/-
The binary32 `logf_p0` with its last rounding on the words (`lfqFnW`, `mathri_logf_p0`) in a
rounding mode `m`: the kernel of `log2f_p0` in `m` (`Mathri.Log2.l2KerGM`), times `RN(log 2)` in
`m`, inside the shell `Mathri.Log2.l2ShellW`; `lfqFnW_runM`: the program run in `m` is the model.
-/
module

public import Mathri.Log.F32.P0.Fn
public import Mathri.Log2.F32.AnyMode.Fn

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The binary64 kernel of `logf_p0` in the mode `m`. -/
def lfqKerM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) : Binary64 :=
  mul64M m (l2KerGM m W (l2qTailM m q1 q2 q3) x) (f64w wLn2)

/-- The program with its last rounding on the words, mode-independent: `mathri_logf_p0`. -/
def lfqFnW (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellWIR (.mul64 (l2KerIRG W (l2qTailIR q1 q2 q3)) (.f64 wLn2))⟩

/-- **The program in the mode `m` is the model.** -/
theorem lfqFnW_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lfqFnW W q1 q2 q3 name).runM m x = l2ShellW (lfqKerM m W q1 q2 q3) x := by
  refine l2ShellWIR_evalM m (fun ux x => ?_) x
  simp only [Exp.evalM, l2qKerIR_evalM, lfqKerM]

end Mathri.Log
