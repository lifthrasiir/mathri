/-
The binary32 `log2` `p0` programs with the last rounding `Mathri.F32.rndBIR` (the conversion in
round-to-nearest, on the words in the other modes), inside the shell `Mathri.Log2.l2ShellBIR`:
around the kernel with FMA (`l2qFnB`, `mathri_log2f_p0`) or the FMA-free kernel (`l2nFnB`, its
FMA-free variant). `…_runM`: the program run in the mode `m` is the model; `…_faithful`: both are
faithful in every rounding mode, with no axiom, from the kernels' bound `0.6·2^-26·|log2 x| + 16η`
(`Mathri.Log2.l2qKerM_spec`, `Mathri.Log2.l2nKerM_spec`) and `Mathri.Log2.l2ShellR_faithful`.
-/
module

public import Mathri.Log2.F32.P0.Shell
public import Mathri.Log2.F32.P0.NoFma.Poly
import Mathri.Log2.F32.AnyMode.Poly
import Mathri.Log2.F32.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The program with FMA: `mathri_log2f_p0`. -/
def l2qFnB (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellBIR (l2KerIRG W (l2qTailIR q1 q2 q3))⟩

/-- The FMA-free program with the same last rounding: `mathri_log2f_p0` without FMA. -/
def l2nFnB (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellBIR (l2KerIRG W (l2nTailIR q1 q2 q3))⟩

/-- **The program with FMA in the mode `m` is the model.** -/
private theorem l2qFnB_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (l2qFnB W q1 q2 q3 name).runM m x =
      l2ShellR (F32.rndBF m) (l2KerGM m W (l2qTailM m q1 q2 q3)) x :=
  l2ShellBIR_evalM m (l2qKerIR_evalM m W q1 q2 q3) x

/-- **The FMA-free program in the mode `m` is the model.** -/
private theorem l2nFnB_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (l2nFnB W q1 q2 q3 name).runM m x =
      l2ShellR (F32.rndBF m) (l2KerGM m W (l2nTailM m q1 q2 q3)) x :=
  l2ShellBIR_evalM m (l2nKerIR_evalM m W q1 q2 q3) x

/-- **`mathri_log2f_p0` is faithful in every rounding mode**, with no axiom. -/
theorem l2qFnB_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    Log2Spec32 ((l2qFnB W q1 q2 q3 name).runM m) 0 := by
  rw [show (l2qFnB W q1 q2 q3 name).runM m = _ from funext (l2qFnB_runM m W q1 q2 q3 name)]
  exact ⟨fun _ hx hpos => l2ShellR_faithful (l2_rndBF_ok m) (e := 6 / 10 / 2 ^ 26) (by norm_num)
    logb2_ok (fun _ hx hpos => l2qKerM_spec m htab hI hx hpos) hx hpos, l2ShellR_ends _ _⟩

/-- **Its FMA-free variant is faithful in every rounding mode**, with no axiom. -/
theorem l2nFnB_faithful {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true) {q1 q2 q3 : Nat}
    {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) (name : String) (m : Mode) :
    Log2Spec32 ((l2nFnB W q1 q2 q3 name).runM m) 0 := by
  rw [show (l2nFnB W q1 q2 q3 name).runM m = _ from funext (l2nFnB_runM m W q1 q2 q3 name)]
  exact ⟨fun _ hx hpos => l2ShellR_faithful (l2_rndBF_ok m) (e := 6 / 10 / 2 ^ 26) (by norm_num)
    logb2_ok (fun _ hx hpos => l2nKerM_spec m htab hI hx hpos) hx hpos, l2ShellR_ends _ _⟩

/-- A program faithful in every mode is in round-to-nearest, for `Mathri.Log2.CertifiedLog2f`. -/
theorem log2Spec32_rn {f : Fn1} (h : Log2Spec32 (f.runM .nearest) 0) : Log2Spec32 f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Log2
