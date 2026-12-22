/-
The binary64 `tgamma_p4` (`Mathri.Tgamma.tgIRm` on the middle path `Mathri.Tgamma.tgMidDIR`) on the
kernels of `log2_cr` (`Mathri.Log2.F64.Inst`) and of `exp2` (`Mathri.Exp2.F64.Inst`):
`mathri_tgamma_p4`, within `2^4` ulp with no axiom, with FMA and without.
-/
module

public import Mathri.Tgamma.F64.P4.Spec
public import Mathri.Tgamma.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Tgamma.F64.P4.Gen

open Mathri.Tgamma

/-- `mathri_tgamma_p4`, with FMA (`nf = false`) or without; the helpers carry the suffix `sfx`. -/
def mk (nf : Bool) (sfx thm : String) : CertifiedTgamma where
  fn := ⟨"mathri_tgamma_p4", tgIRm tgMidDIR nf Log2.F64.Data.W Exp2.F64.Data.W
    ("tgamma_midd" ++ sfx) ("tgamma_exp2" ++ sfx) ("tgamma_pos" ++ sfx) ("tgamma_neg" ++ sfx)⟩
  p := 4
  theorem_ := thm
  sound := by
    have e : IR.Fn1D.run ⟨"mathri_tgamma_p4", tgIRm tgMidDIR nf Log2.F64.Data.W Exp2.F64.Data.W
        ("tgamma_midd" ++ sfx) ("tgamma_exp2" ++ sfx) ("tgamma_pos" ++ sfx)
        ("tgamma_neg" ++ sfx)⟩ = tgWm tgMidD nf Log2.F64.Data.W Exp2.F64.Data.W :=
      funext fun x => tgIRm_evalP tgMidDIR tgMidD
        (fun y ρ => by cases ρ; exact tgMidDIR_evalP _ y) nf _ _ _ _ _ _ x
    rw [e]
    exact tgWD_spec nf Log2.F64.Inst.inst Exp2.F64.Inst.inst

/-- `mathri_tgamma_p4` with FMA. -/
def p4 : CertifiedTgamma := mk false "" "Mathri.Tgamma.F64.P4.Gen.p4"

/-- `mathri_tgamma_p4` without FMA. -/
def p4NoFma : CertifiedTgamma := mk true "_nofma" "Mathri.Tgamma.F64.P4.Gen.p4NoFma"

end Mathri.Tgamma.F64.P4.Gen
