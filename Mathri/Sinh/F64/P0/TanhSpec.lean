/-
The binary64 `tanh`'s `p0` with one division (`Mathri.Sinh.tanhP0F64`) is faithful
(`tanhP0Fn64_spec`), with no axiom: the shell's proof around any paths (`Mathri.Sinh.tanhK_spec`)
on the polynomial path by Estrin's scheme (`Mathri.Sinh.thPolyEF_good`), the kernel of `exp`
(`Mathri.Exp.efKer64F_spec`) and the quotient with one division (`Mathri.Sinh.thDiv1F_good`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.P0.TanhFn
public import Mathri.Sinh.Spec
public import Mathri.Exp.F64.Kernel
import Mathri.Sinh.F64.P0.TanhPoly
import Mathri.Sinh.F64.P0.TanhDiv
import Mathri.Sinh.F64.TanhSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.Exp

/-- **`p0` with one division as a program is faithful.** -/
theorem tanhP0Fn64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (name : String) : TanhSpec64 (tanhP0Fn64 E name).run 0 := by
  rw [show (tanhP0Fn64 E name).run = tanhP0F64 E from funext (tanhP0Fn64_run E name)]
  exact tanhK_spec thPolyEF_good (fun _ hx hl hhi => efKer64F_spec hI hx hl hhi) thDiv1F_good

end Mathri.Sinh
