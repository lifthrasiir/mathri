/-
The binary32 `logf_p0`: the kernel of `log2f_p0` (`Mathri.Log2.F32.P0.Fn`), times `RN(log 2)` in
binary64, rounded once to binary32 inside the same shell (`Mathri.Log2.l2Shell`). The kernel is within
`0.6·2^-26·|log2 x| + 8η` of `log2 x`, so the product within `2^-26·|log x| + 7η` of `log x`, and the
function is faithful (`lfqFn_faithful`).
-/
module

public import Mathri.Log.F32.Spec
public import Mathri.Log2.F32.P0.Fn

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The function an instance names. -/
def lfqFn (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellIR (.mul64 (l2KerIRG W (l2qTailIR q1 q2 q3)) (.f64 wLn2)) []⟩

private theorem lfqFn_run (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (lfqFn W q1 q2 q3 name).run x = l2Shell (fun x => l2qKerF W q1 q2 q3 x * f64w wLn2) [] x := by
  refine l2ShellIR_run (fun ux x => ?_) [] _ x
  simp only [Exp.evalP, l2qKerIR_eval]

/-- **Faithful**, with no axiom. -/
private theorem lfqFn_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) :
    LogSpec32 (lfqFn W q1 q2 q3 name).run 0 := by
  have hrun : (lfqFn W q1 q2 q3 name).run = l2Shell (fun x => l2qKerF W q1 q2 q3 x * f64w wLn2) [] :=
    funext (lfqFn_run W q1 q2 q3 name)
  rw [hrun]
  exact lfShell_faithful (by norm_num) le_rfl (fun x hx hpos => l2qKer_spec htab hI hx hpos)

end Mathri.Log
