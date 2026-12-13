/-
The FMA-free variant of the binary32 `logf_p0` (`Mathri.Log.F32.P0.Fn`): the FMA-free kernel of
`log2f_p0` (`Mathri.Log2.F32.P0.NoFma`), times `RN(log 2)`. Its kernel keeps the bound of the FMA
version, so the function is faithful (`lfnFn_faithful`).
-/
module

public import Mathri.Log.F32.P0.Fn
public import Mathri.Log2.F32.P0.NoFma

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The function an instance names. -/
def lfnFn (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellIR (.mul64 (l2KerIRG W (l2nTailIR q1 q2 q3)) (.f64 wLn2)) []⟩

private theorem lfnFn_run (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lfnFn W q1 q2 q3 name).run x = l2Shell (fun x => l2nKerF W q1 q2 q3 x * f64w wLn2) [] x := by
  refine l2ShellIR_run (fun ux x => ?_) [] _ x
  simp only [Exp.evalP, l2nKerIR_eval]

/-- **Faithful**, with no axiom. -/
theorem lfnFn_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) :
    LogSpec32 (lfnFn W q1 q2 q3 name).run 0 := by
  have hrun : (lfnFn W q1 q2 q3 name).run = l2Shell (fun x => l2nKerF W q1 q2 q3 x * f64w wLn2) [] :=
    funext (lfnFn_run W q1 q2 q3 name)
  rw [hrun]
  exact lfShell_faithful (by norm_num) le_rfl (fun x hx hpos => l2nKer_spec htab hI hx hpos)

end Mathri.Log
