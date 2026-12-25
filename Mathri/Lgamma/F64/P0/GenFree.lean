/-
The binary64 `lgamma_p0` (`Mathri.Lgamma.lgIR`) on the kernel of `log2_cr`
(`Mathri.Log2.F64.Inst`): `mathri_lgamma_p0_free`, faithful with no axiom, with FMA and without.
`P0.Gen` runs it behind the quick kernel.
-/
module

public import Mathri.Lgamma.F64.P0.Spec
public import Mathri.Lgamma.Promise
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Lgamma.F64.P0.GenFree

open Mathri.Lgamma

/-- `mathri_lgamma_p0_free`, with FMA (`nf = false`) or without; the helpers carry the suffix `sfx`. -/
def mk (nf : Bool) (sfx thm : String) : CertifiedLgamma where
  fn := ⟨"mathri_lgamma_p0_free", lgIR nf Log2.F64.Data.W ("lgamma_mid" ++ sfx) ("lgamma_pos" ++ sfx)
    ("lgamma_neg" ++ sfx) ("lgamma_tiny" ++ sfx)⟩
  p := 0
  theorem_ := thm
  sound := by
    have e : IR.Fn1D.run ⟨"mathri_lgamma_p0_free", lgIR nf Log2.F64.Data.W ("lgamma_mid" ++ sfx)
        ("lgamma_pos" ++ sfx) ("lgamma_neg" ++ sfx) ("lgamma_tiny" ++ sfx)⟩ =
        lgW nf Log2.F64.Data.W := funext fun x => lgIR_evalP _ _ _ _ _ _ x
    rw [e]
    exact lgW_spec nf Log2.F64.Inst.inst

/-- `mathri_lgamma_p0_free` with FMA. -/
def p0 : CertifiedLgamma := mk false "" "Mathri.Lgamma.F64.P0.GenFree.p0"

/-- `mathri_lgamma_p0_free` without FMA. -/
def p0NoFma : CertifiedLgamma := mk true "_nofma" "Mathri.Lgamma.F64.P0.GenFree.p0NoFma"

/-- With FMA (`nf = false`) or without. -/
def ofNf (nf : Bool) : CertifiedLgamma := mk nf (if nf then "_nofma" else "") ""

theorem ofNf_spec (nf : Bool) : LgammaSpec64 (ofNf nf).fn.run 0 := (ofNf nf).sound

end Mathri.Lgamma.F64.P0.GenFree
