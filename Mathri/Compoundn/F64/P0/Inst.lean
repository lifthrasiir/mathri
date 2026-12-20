/-
The binary64 `compoundn` within an ulp (`Mathri.Compoundn.compoundn_p0f`), with FMA and without: the
shell `compoundnIR` around the core `compoundn_core` (`compoundn_core_nofma`), on the kernels of
`log2_cr` (`Mathri.Log2.F64.Inst`) and of `exp2` (`Mathri.Exp2.F64.Inst`). No axiom.
-/
module

public import Mathri.Compoundn.F64.P0.Spec
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Compoundn.F64.P0.Inst

open Mathri.Compoundn Mathri.Pow Mathri.IR

/-- The core, as the C function `compoundn_core` (`compoundn_core_nofma` without FMA). -/
def mag (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  cnCallIR nf (if nf then "compoundn_core_nofma" else "compoundn_core") Log2.F64.Data.W
    Exp2.F64.Data.W x n

theorem mag_ok (nf : Bool) : CnMagOK (mag nf) (cnMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
  cnCallIR_ok _ _ _ _

/-- `mathri_compoundn_p0`, with or without FMA. -/
def compoundnP0 (nf : Bool) (thm : String) : CertifiedCompoundn where
  fn := ⟨"mathri_compoundn_p0", compoundnIR (mag nf)⟩
  p := 0
  theorem_ := thm
  sound := by
    have h : (⟨"mathri_compoundn_p0", compoundnIR (mag nf)⟩ : Fn2ND).run =
        compoundnG (cnMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun n => by
        unfold Fn2ND.run Exp.eval
        exact compoundnIR_eval (mag_ok nf) x n
    rw [h]
    exact compoundn_p0f Log2.F64.Inst.inst Exp2.F64.Inst.inst
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by cases nf <;> decide +kernel) _

/-- `mathri_compoundn_p0` with FMA. -/
def compoundn_p0 : CertifiedCompoundn := compoundnP0 false "Mathri.Compoundn.F64.P0.Inst.compoundn_p0"

/-- `mathri_compoundn_p0` without FMA. -/
def compoundn_p0NoFma : CertifiedCompoundn :=
  compoundnP0 true "Mathri.Compoundn.F64.P0.Inst.compoundn_p0NoFma"

end Mathri.Compoundn.F64.P0.Inst
