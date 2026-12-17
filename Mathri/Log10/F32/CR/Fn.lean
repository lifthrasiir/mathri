/-
`mathri_log10f_cr` with one polynomial (after RLIBM; docs/cellpoly.md), as a MathriIR program and
its Lean model in the mode `m`: the program of `mathri_logf_cr` (`Mathri.Log2.lcpFnE`) with
`LG2 = RN(log10 2)` (`Mathri.Log10.wLg2`) in place of `RN(log 2)`:

    y2 = the kernel of `mathri_log2f_cr`           (`Mathri.Log2.lcpKerM`)
    y  = LG2·y2                                     rounded in the caller's mode

in the shell of `mathri_log2f_cr` (`Mathri.Log2.lcpShell`). The exceptions of the shell hold, besides
the inputs the polynomial misses, the powers of ten `10^k` (`k = 1 … 10`), with the binary64 `k`:
there `log10 x = k` is exact, and its rounding in every mode is `k` itself.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Fn
public import Mathri.Log10.Err

@[expose] public section

namespace Mathri.Log10

open Mathri.Log2 Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The kernel of `log10f` in the mode `m`: `LG2·y2`. -/
def lgcpKerM (m : Mode) (W : L2Words) (C : CPWords) (x : Binary32) : Binary64 :=
  mul64M m (f64w wLg2) (lcpKerM m W C x)

/-- The kernel of `log10f`. -/
def lgcpKerIR (W : L2Words) (C : CPWords) : Exp [.u32, .f32] .f64 :=
  .mul64 (.f64 wLg2) (lcpKerIR W C)

/-- `mathri_log10f_cr`. -/
def lgcpFn (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, lcpShellIR H E (lgcpKerIR W C)⟩

private theorem lgcpKerIR_evalM (m : Mode) (W : L2Words) (C : CPWords) (ux : BitVec 32)
    (x : Binary32) :
    (lgcpKerIR W C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lgcpKerM m W C x := by
  simp only [lgcpKerIR, lcpKerIR, l2KerIRG, l2TabIR, cpTailIR, cpPolyIR, Exp.evalM, Env.get]
  rfl

private theorem cpExcIR_evalM' (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) (k : Exp [.u32, .f32] .f32) (ux : BitVec 32)
    (x : Binary32) :
    (cpExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cpExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact cpExcIR_evalM m hok k ux x

/-- **`mathri_log10f_cr` in the mode `m` is the model.** -/
theorem lgcpFn_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (lgcpFn W C E H name).runM m x = lcpShell m E (lgcpKerM m W C) x := by
  show (lcpShellIR H E (lgcpKerIR W C)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons x .nil) = _
  unfold lcpShellIR lcpShell
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM' m hok, lgcpKerIR_evalM]
  rfl

end Mathri.Log10
