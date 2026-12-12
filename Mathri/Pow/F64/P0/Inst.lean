/-
The binary64 powers p0 (`Mathri.Pow.powG`, `Mathri.Pow.powrG`) on the core `pdMagW`: the kernel of
`log2_cr` (`Mathri.Log2.F64.Inst`) and the kernel of `exp2` (`Mathri.Exp2.F64.Inst`):
`mathri_pow_p0` and `mathri_powr_p0`, within an ulp with no axiom.
-/
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.Promise
import Mathri.Log2.F64.Inst
import Mathri.Exp2.F64.Inst

namespace Mathri.Pow.F64.P0.Inst

open Mathri.Pow Mathri.IR

/-- The core, as the C function `pow_core`. -/
def mag {Γ : List Ty} (ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  pdCallIR "pow_core" Log2.F64.Data.W Exp2.F64.Data.W ax y

theorem mag_ok : PdMagOK mag (pdMagW Log2.F64.Data.W Exp2.F64.Data.W) :=
  pdCallIR_ok _ _ _

def pow_p0 : CertifiedPow where
  fn := ⟨"mathri_pow_p0", powIR mag⟩
  p := 0
  theorem_ := "Mathri.Pow.F64.P0.Inst.pow_p0"
  sound := by
    have h : (⟨"mathri_pow_p0", powIR mag⟩ : Fn2D).run = powG (pdMagW Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun y => powIR_eval mag_ok x y
    rw [h]
    exact Mathri.Pow.pow_p0 Log2.F64.Inst.inst Exp2.F64.Inst.inst

def powr_p0 : CertifiedPowr where
  fn := ⟨"mathri_powr_p0", powrIR mag⟩
  p := 0
  theorem_ := "Mathri.Pow.F64.P0.Inst.powr_p0"
  sound := by
    have h : (⟨"mathri_powr_p0", powrIR mag⟩ : Fn2D).run = powrG (pdMagW Log2.F64.Data.W Exp2.F64.Data.W) :=
      funext fun x => funext fun y => powrIR_eval mag_ok x y
    rw [h]
    exact Mathri.Pow.powr_p0 Log2.F64.Inst.inst Exp2.F64.Inst.inst

end Mathri.Pow.F64.P0.Inst
