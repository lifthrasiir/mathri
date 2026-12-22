/-
`mathri_rsqrtf_p2` as MathriIR and as its Lean model in the rounding mode `m`: on a finite
`x > 0`, `1 / √x` in binary32 arithmetic, a square root and a division (`p2K`), inside the shell
of `Mathri.Rsqrt.F32.Shell`.
-/
module

public import Mathri.Rsqrt.F32.Shell
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Rsqrt.F32.P2

open Mathri.IR FloatLib.Floats

/-- The word of `1.0f`. -/
def oneW : Nat := 0x3f800000

/-- The kernel in the mode `m`: `1 / √x`, each operation rounded in `m`. -/
noncomputable def p2K (m : Mode) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits oneW : Binary32) (ExecFloat.Binary.sqrt x m) m

/-- The kernel in the context `[w, x]`. -/
def kerIR : Exp [.u32, .f32] .f32 := .div (.f32 oneW) (.sqrt (v# 1))

/-- The program. -/
def fn : Fn1 := ⟨"mathri_rsqrtf_p2", rsOfKer kerIR⟩

theorem fn_runM (m : Mode) (x : Binary32) : fn.runM m x = rsShellF (p2K m) x :=
  rsOfKer_runM kerIR p2K "mathri_rsqrtf_p2" (fun _ _ => rfl) m x

end Mathri.Rsqrt.F32.P2
