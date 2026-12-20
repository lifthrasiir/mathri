/-
The binary64 `rootn` within an ulp (`Mathri.Rootn.rootn_p0f`), with FMA and without: the shell
`rootnIR` around the core `rootn_core` (`rootn_core_nofma`), on the kernels of `log2_cr`
(`Mathri.Log2.F64.Inst`) and of `exp2` (`Mathri.Exp2.F64.Inst`). No axiom.
-/
module

public import Mathri.Rootn.F64.P0.Spec
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Rootn.F64.P0.Inst

open Mathri.Rootn Mathri.Pow Mathri.IR

/-- The core, as the C function `rootn_core` (`rootn_core_nofma` without FMA). -/
def mag (nf : Bool) {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  rtCallIR nf (if nf then "rootn_core_nofma" else "rootn_core") Log2.F64.Data.W Exp2.F64.Data.W ax n

theorem mag_ok (nf : Bool) : PnMagOK (mag nf) (rtMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
  rtCallIR_ok _ _ _ _

/-- `mathri_rootn_p0`, with or without FMA. -/
def rootnP0 (nf : Bool) (thm : String) : CertifiedRootn where
  fn := ⟨"mathri_rootn_p0", rootnIR (mag nf)⟩
  p := 0
  theorem_ := thm
  sound := by
    have h : (⟨"mathri_rootn_p0", rootnIR (mag nf)⟩ : Fn2ND).run =
        rootnG (rtMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun n => rootnIR_eval (mag_ok nf) x n
    rw [h]
    exact rootn_p0f Log2.F64.Inst.inst Exp2.F64.Inst.inst
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by cases nf <;> decide +kernel) _

/-- `mathri_rootn_p0` with FMA. -/
def rootn_p0 : CertifiedRootn := rootnP0 false "Mathri.Rootn.F64.P0.Inst.rootn_p0"

/-- `mathri_rootn_p0` without FMA. -/
def rootn_p0NoFma : CertifiedRootn := rootnP0 true "Mathri.Rootn.F64.P0.Inst.rootn_p0NoFma"

end Mathri.Rootn.F64.P0.Inst
