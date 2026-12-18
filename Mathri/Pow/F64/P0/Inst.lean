/-
The binary64 powers p0 (`Mathri.Pow.powG`, `Mathri.Pow.powrG`, `Mathri.Pow.pownG`) on the cores
`pdMagW` and `pnMagW`: the kernel of `log2_cr` (`Mathri.Log2.F64.Inst`) and the kernel of `exp2`
(`Mathri.Exp2.F64.Inst`): `mathri_pow_p0`, `mathri_powr_p0` and `mathri_pown_p0`, within an ulp
with no axiom.

The FMA-free variants (`pow_p0NoFma`, …) run the same steps with the operations of
`Mathri.Pow.F64.Ops` without FMA, in the cores `pow_core_nofma` and `pown_core_nofma`.
-/
module

public import Mathri.Pow.F64.P0.SpecN
import Mathri.Pow.Promise
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst
public import Mathri.Pow.F64.P0.Spec
public import Mathri.Pow.F64.FastWrap

@[expose] public section

namespace Mathri.Pow.F64.P0.Inst

open Mathri.Pow Mathri.IR

/-- The core, as the C function `pow_core` (`pow_core_nofma` without FMA). -/
def mag (nf : Bool) {Γ : List Ty} (ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  pdCallIR nf (if nf then "pow_core_nofma" else "pow_core") Log2.F64.Data.W Exp2.F64.Data.W ax y

theorem mag_ok (nf : Bool) : PdMagOK (mag nf) (pdMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
  pdCallIR_ok _ _ _

/-- `mathri_pow_p0`, with or without FMA. -/
def powP0 (nf : Bool) (thm : String) : CertifiedPow where
  fn := ⟨"mathri_pow_p0", powP0FastIR nf Log2.F64.Data.W Exp2.F64.Data.W
    (if nf then "pow_p0_nofma_slow" else "pow_p0_slow") (powIR (mag nf))⟩
  p := 0
  theorem_ := thm
  sound := by
    have h : (⟨"mathri_pow_p0", powP0FastIR nf Log2.F64.Data.W Exp2.F64.Data.W
        (if nf then "pow_p0_nofma_slow" else "pow_p0_slow") (powIR (mag nf))⟩ : Fn2D).run =
        powG (pdMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun y => powP0Fast_eval nf Log2.F64.Data.W Exp2.F64.Data.W _ (mag nf) (mag_ok nf) x y
    rw [h]
    exact Mathri.Pow.pow_p0 Log2.F64.Inst.inst Exp2.F64.Inst.inst

/-- `mathri_powr_p0`, with or without FMA. -/
def powrP0 (nf : Bool) (thm : String) : CertifiedPowr where
  fn := ⟨"mathri_powr_p0", powP0FastIR nf Log2.F64.Data.W Exp2.F64.Data.W
    (if nf then "powr_p0_nofma_slow" else "powr_p0_slow") (powrIR (mag nf))⟩
  p := 0
  theorem_ := thm
  sound := by
    have h : (⟨"mathri_powr_p0", powP0FastIR nf Log2.F64.Data.W Exp2.F64.Data.W
        (if nf then "powr_p0_nofma_slow" else "powr_p0_slow") (powrIR (mag nf))⟩ : Fn2D).run =
        powrG (pdMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun y => powrP0Fast_eval nf Log2.F64.Data.W Exp2.F64.Data.W _ (mag nf) (mag_ok nf) x y
    rw [h]
    exact Mathri.Pow.powr_p0 Log2.F64.Inst.inst Exp2.F64.Inst.inst

/-- `pown`'s core, as the C function `pown_core` (`pown_core_nofma` without FMA). -/
def magN (nf : Bool) {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  pnCallIR nf (if nf then "pown_core_nofma" else "pown_core") Log2.F64.Data.W Exp2.F64.Data.W ax n

theorem magN_ok (nf : Bool) : PnMagOK (magN nf) (pnMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
  pnCallIR_ok _ _ _

/-- `mathri_pown_p0`, with or without FMA. -/
def pownP0 (nf : Bool) (thm : String) : CertifiedPown where
  fn := ⟨"mathri_pown_p0", pownP0FastIR (magN nf)
    (if nf then "pown_p0_nofma_slow" else "pown_p0_slow")⟩
  p := 0
  theorem_ := thm
  sound := by
    have h : (⟨"mathri_pown_p0", pownP0FastIR (magN nf)
        (if nf then "pown_p0_nofma_slow" else "pown_p0_slow")⟩ : Fn2ND).run =
        pownG (pnMagW nf Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun n => pownP0Fast_eval (magN_ok nf) _ x n
    rw [h]
    exact Mathri.Pow.pown_p0 Log2.F64.Inst.inst Exp2.F64.Inst.inst
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by cases nf <;> decide +kernel) _

def pow_p0 : CertifiedPow := powP0 false "Mathri.Pow.F64.P0.Inst.pow_p0"
def powr_p0 : CertifiedPowr := powrP0 false "Mathri.Pow.F64.P0.Inst.powr_p0"
def pown_p0 : CertifiedPown := pownP0 false "Mathri.Pow.F64.P0.Inst.pown_p0"

/-- `mathri_pow_p0` without FMA. -/
def pow_p0NoFma : CertifiedPow := powP0 true "Mathri.Pow.F64.P0.Inst.pow_p0NoFma"
/-- `mathri_powr_p0` without FMA. -/
def powr_p0NoFma : CertifiedPowr := powrP0 true "Mathri.Pow.F64.P0.Inst.powr_p0NoFma"
/-- `mathri_pown_p0` without FMA. -/
def pown_p0NoFma : CertifiedPown := pownP0 true "Mathri.Pow.F64.P0.Inst.pown_p0NoFma"

end Mathri.Pow.F64.P0.Inst
