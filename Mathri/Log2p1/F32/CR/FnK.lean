module

public import Mathri.Log2p1.F32.CR.Spec
import Mathri.Log2.F32.CR.CellPoly.Fn

/-!
# `mathri_log2p1f_cr` with a kernel of another name

`Mathri.Log2p1.lpFnCR` calls its kernel `log2p1f_cr_ker` in C. The program with FMA and its
FMA-free variant are printed into one C file, so the one with FMA names its kernel otherwise
(`lpFnCRK`). The name is not part of the semantics: the program runs as `lpFnCR`
(`lpFnCRK_runM`), and keeps its promise under the same checks (`lpCRK_spec`).
-/

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats

/-- `lpFnCR` with the kernel printed as the C function `kname`. -/
def lpFnCRK (kname : String) (W : L2Words) (C : CPWords) (E : List (ℕ × ℕ)) (H : ExHash)
    (name : String) : Fn1 :=
  ⟨name, lpShellIR (fun e => cpExcIR H E (.rnd e)) (lpSmallIR lpW)
    (lpMainIR kname (lcpKerIR W C) lpW)⟩

/-- The kernel's name does not change the program in any mode. -/
theorem lpFnCRK_runM (m : Mode) (kname : String) (W : L2Words) (C : CPWords)
    {E : List (ℕ × ℕ)} {H : ExHash} (hok : E = [] ∨ cpHashOK H E = true) (name : String) :
    (lpFnCRK kname W C E H name).runM m = (lpFnCR W C E H name).runM m := by
  rw [lpFnCR_runM m W C hok name]
  funext x
  refine lpShellIR_evalM m (fin := fun e => cpExcIR H E (.rnd e))
    (finF := fun ux k => cpExc m E ux (rndM m k)) (fun e ux x => ?_)
    (fun _ x => lpSmallIR_evalM m lpW _ x)
    (fun ux x => lpMainIR_evalM m _ (lcpKerIR_evalM m W C) lpW ux x) x
  rcases hok with rfl | hok
  · rfl
  · rw [cpExcIR_evalM m hok]; rfl

/-- **`lpFnCRK` is correctly rounded in every mode**, under the checks of `lpCR_spec`. -/
theorem lpCRK_spec (kname : String) {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hI : CPInst C c) (hacc : CPAcc c)
    {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)} {H : ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (hax : Mathri.TMD.Log2p1fCell near)
    (hE : lpExcOK E near = true) (hN : lpNearExc E near ev = true)
    (hev : lpEvalOK near ev = true) (hrun : ∀ m, lpEvalRun m W C ev = true) (name : String)
    (m : Mode) :
    Log2p1Spec32RM m ((lpFnCRK kname W C E H name).runM m) := by
  rw [lpFnCRK_runM m kname W C hH name]
  exact lpCR_spec htab hI hacc hH hax hE hN hev hrun name m

end Mathri.Log2p1
