/-
The binary64 `tgamma_p0` (`Mathri.Tgamma.tgIR`) on the kernels of `log2_cr`
(`Mathri.Log2.F64.Inst`) and of `exp2` (`Mathri.Exp2.F64.Inst`): `mathri_tgamma_p0_free`, faithful with
no axiom, with FMA and without. `P0.Gen` runs it behind the quick kernel.
-/
module

public import Mathri.Tgamma.F64.P0.Spec
public import Mathri.Tgamma.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Tgamma.F64.P0.GenFree

open Mathri.Tgamma

/-- `mathri_tgamma_p0_free`, with FMA (`nf = false`) or without; the helpers carry the suffix `sfx`;
`out`: the C functions for Stirling's series, the reflection and their parts, if they get names of their
own. -/
def mk (nf : Bool) (sfx thm : String) (out : String → Option String := fun _ => none) :
    CertifiedTgamma where
  fn := ⟨"mathri_tgamma_p0_free", tgIR nf Log2.F64.Data.W Exp2.F64.Data.W ("tgamma_mid" ++ sfx)
    ("tgamma_exp2" ++ sfx) ((out "tgamma_pos").getD ("tgamma_pos" ++ sfx))
    ((out "tgamma_neg").getD ("tgamma_neg" ++ sfx)) out⟩
  p := 0
  theorem_ := thm
  sound := by
    have e : IR.Fn1D.run ⟨"mathri_tgamma_p0_free", tgIR nf Log2.F64.Data.W Exp2.F64.Data.W
        ("tgamma_mid" ++ sfx) ("tgamma_exp2" ++ sfx) ((out "tgamma_pos").getD ("tgamma_pos" ++ sfx))
        ((out "tgamma_neg").getD ("tgamma_neg" ++ sfx)) out⟩ =
        tgW nf Log2.F64.Data.W Exp2.F64.Data.W := funext fun x => tgIR_evalP _ _ _ _ _ _ _ x _
    rw [e]
    exact tgW_spec nf Log2.F64.Inst.inst Exp2.F64.Inst.inst

/-- `mathri_tgamma_p0_free` with FMA. -/
def p0 : CertifiedTgamma := mk false "" "Mathri.Tgamma.F64.P0.GenFree.p0"

/-- `mathri_tgamma_p0_free` without FMA. -/
def p0NoFma : CertifiedTgamma := mk true "_nofma" "Mathri.Tgamma.F64.P0.GenFree.p0NoFma"

/-- `p0NoFma` for binary32 functions, which run it on 16 lanes: there the stack frame of the reflection
exceeds a page unless its parts are functions of their own (`Mathri.Emit.Vec.isFramed`). -/
def p0Wide : CertifiedTgamma :=
  mk true "_nofma" "Mathri.Tgamma.F64.P0.GenFree.p0Wide" fun part => some (part ++ "_frame_nofma")

/-- With FMA (`nf = false`) or without. -/
def ofNf (nf : Bool) : CertifiedTgamma := mk nf (if nf then "_nofma" else "") ""

theorem ofNf_spec (nf : Bool) : TgammaSpec64 (ofNf nf).fn.run 0 := (ofNf nf).sound

end Mathri.Tgamma.F64.P0.GenFree
