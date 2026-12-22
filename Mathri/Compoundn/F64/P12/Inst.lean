/-
The binary64 `compoundn` within `2^12` ulp (`Mathri.Compoundn.compoundnG` on the core `cqMagW`): the
fast paths of `log2_p1` (`Mathri.Log2.F64.P1.Data.P2`) and `exp2_p1` (`Mathri.Exp2.F64.P1.Data.T`)
on `t = fma(nd, Lk, nd·ck)`; `mathri_compoundn_p12`, with no axiom. `|x| < 2^-450` and `|n| > 2^53`
run p0's core (`Mathri.Log2.F64.Data.W`, `Mathri.Exp2.F64.Data.W`).

The program needs FMA: the FMA-free ladder runs `mathri_compoundn_p0`'s program for this name.
-/
module

public import Mathri.Compoundn.F64.P12.Spec
public import Mathri.Pow.F64.P12.Inst
public import Mathri.Compoundn.F64.P0.Inst

@[expose] public section

namespace Mathri.Compoundn.F64.P12.Inst

open Mathri.Compoundn Mathri.Pow Mathri.IR

/-- The core, as the C function `compoundn_core_p12`. -/
def mag {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  cqCallIR Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T Log2.F64.Data.W
    Exp2.F64.Data.W x n

theorem mag_ok : CnMagOK mag (cqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T
    Log2.F64.Data.W Exp2.F64.Data.W) :=
  cqCallIR_ok _ _ _ _ _

/-- `mathri_compoundn_p12`. -/
def compoundn_p12 : CertifiedCompoundn where
  fn := ⟨"mathri_compoundn_p12", compoundnIR mag⟩
  p := 12
  theorem_ := "Mathri.Compoundn.F64.P12.Inst.compoundn_p12"
  sound := by
    have h : (⟨"mathri_compoundn_p12", compoundnIR mag⟩ : Fn2ND).run =
        compoundnG (cqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T Log2.F64.Data.W
          Exp2.F64.Data.W) :=
      funext fun x => funext fun n => by
        unfold Fn2ND.run Exp.eval
        exact compoundnIR_eval mag_ok x n
    rw [h]
    exact Mathri.Compoundn.compoundn_p12 Log2.F64.P1.Data.inst2 Pow.F64.P12.Inst.exp2P1
      Log2.F64.Inst.inst Exp2.F64.Inst.inst
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by decide +kernel) _

end Mathri.Compoundn.F64.P12.Inst
