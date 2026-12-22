/-
`mathri_rsqrt_p2` as MathriIR and as its Lean model in the rounding mode `m`: on a finite
`x > 0`, `1 / √x` in binary64 arithmetic, a square root and a division (`p2K`), inside the shell
of `Mathri.Rsqrt.F64.Shell`.
-/
module

public import Mathri.Rsqrt.F64.Shell
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Rsqrt.F64.P2

open Mathri.IR FloatLib.Floats

/-- The word of `1.0`. -/
def oneW : Nat := 0x3ff0000000000000

/-- The kernel in the mode `m`: `1 / √x`, each operation rounded in `m`. -/
noncomputable def p2K (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits oneW : Binary64) (ExecFloat.Binary.sqrt x m) m

/-- The kernel in the context `[w, x]`. -/
def kerIR : Exp [.u64, .f64] .f64 := .div64 (.f64 oneW) (.sqrt64 (v# 1))

/-- The program. -/
def fn : Fn1D := ⟨"mathri_rsqrt_p2", rsOfKer64 kerIR⟩

theorem fn_runM (m : Mode) (x : Binary64) : fn.runM m x = rsShell64 (p2K m) x :=
  rsOfKer64_runM kerIR p2K "mathri_rsqrt_p2" (fun _ _ => rfl) m x

end Mathri.Rsqrt.F64.P2
