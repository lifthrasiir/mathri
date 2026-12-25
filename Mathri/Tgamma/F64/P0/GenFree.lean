/-
The binary64 `tgamma_p0` (`Mathri.Tgamma.tgIR`) on the kernels of `log2_cr`
(`Mathri.Log2.F64.Inst`) and of `exp2` (`Mathri.Exp2.F64.Inst`): `mathri_tgamma_p0_free`, faithful with
no axiom, with FMA and without. Not in the registry: `mathri_tgamma_p0` (`P0.Gen`) is faster, on the
axiom of `_cr`.
-/
module

public import Mathri.Tgamma.F64.P0.Spec
public import Mathri.Tgamma.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Tgamma.F64.P0.GenFree

open Mathri.Tgamma

/-- `mathri_tgamma_p0_free`, with FMA (`nf = false`) or without; the helpers carry the suffix `sfx`. -/
def mk (nf : Bool) (sfx thm : String) : CertifiedTgamma where
  fn := ⟨"mathri_tgamma_p0_free", tgIR nf Log2.F64.Data.W Exp2.F64.Data.W ("tgamma_mid" ++ sfx)
    ("tgamma_exp2" ++ sfx) ("tgamma_pos" ++ sfx) ("tgamma_neg" ++ sfx)⟩
  p := 0
  theorem_ := thm
  sound := by
    have e : IR.Fn1D.run ⟨"mathri_tgamma_p0_free", tgIR nf Log2.F64.Data.W Exp2.F64.Data.W
        ("tgamma_mid" ++ sfx) ("tgamma_exp2" ++ sfx) ("tgamma_pos" ++ sfx) ("tgamma_neg" ++ sfx)⟩ =
        tgW nf Log2.F64.Data.W Exp2.F64.Data.W := funext fun x => tgIR_evalP _ _ _ _ _ _ _ x
    rw [e]
    exact tgW_spec nf Log2.F64.Inst.inst Exp2.F64.Inst.inst

/-- `mathri_tgamma_p0_free` with FMA. -/
def p0 : CertifiedTgamma := mk false "" "Mathri.Tgamma.F64.P0.GenFree.p0"

/-- `mathri_tgamma_p0_free` without FMA. -/
def p0NoFma : CertifiedTgamma := mk true "_nofma" "Mathri.Tgamma.F64.P0.GenFree.p0NoFma"

end Mathri.Tgamma.F64.P0.GenFree
