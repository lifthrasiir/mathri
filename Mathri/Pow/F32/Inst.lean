/-
The binary32 powers (`Mathri.Pow.F32.Fn`) on the kernel of `log2f` (`Mathri.Log2.F32.Inst`) and the
core of `exp2f` (`Mathri.Exp2.F32.Inst`): `mathri_powf_p0`, `mathri_pownf_p0` and `mathri_powrf_p0`, faithful with no
axiom.
-/
import Mathri.Pow.F32.P0.Spec
import Mathri.Log2.F32.Inst
import Mathri.Exp2.F32.Inst

namespace Mathri.Pow.F32.Inst

open Mathri.Pow Mathri.IR

/-- The core with the faithful tail. -/
def magP0 {Γ : List Ty} (ax : Exp Γ .u32) (yd : Exp Γ .f64) : Exp Γ .u32 :=
  pwCallIR (Mathri.Log2.l2KerIR Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0IR ax yd

theorem magP0_ok : PwMagOK magP0 (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0) :=
  pwCallIR_ok (l2KerIR_ok _) _ (pwTailP0_ok _)

def powf_p0 : CertifiedPowf where
  fn := ⟨"mathri_powf_p0", powfIR magP0⟩
  p := 0
  theorem_ := "Mathri.Pow.F32.Inst.powf_p0"
  sound := by
    have h : (⟨"mathri_powf_p0", powfIR magP0⟩ : Fn2).run =
        powfG (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0) :=
      funext fun x => funext fun y => powfIR_eval magP0_ok x y
    rw [h]
    exact Mathri.Pow.powf_p0 Log2.F32.Inst.inst Exp2.F32.Inst.inst

def pownf_p0 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p0", pownfIR magP0⟩
  p := 0
  theorem_ := "Mathri.Pow.F32.Inst.pownf_p0"
  sound := by
    have h : (⟨"mathri_pownf_p0", pownfIR magP0⟩ : Fn2N).run =
        pownfG (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0) :=
      funext fun x => funext fun n => pownfIR_eval magP0_ok x n
    rw [h]
    exact Mathri.Pow.pownf_p0 Log2.F32.Inst.inst Exp2.F32.Inst.inst

def powrf_p0 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p0", powrfIR magP0⟩
  p := 0
  theorem_ := "Mathri.Pow.F32.Inst.powrf_p0"
  sound := by
    have h : (⟨"mathri_powrf_p0", powrfIR magP0⟩ : Fn2).run =
        powrfG (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0) :=
      funext fun x => funext fun y => powrfIR_eval magP0_ok x y
    rw [h]
    exact Mathri.Pow.powrf_p0 Log2.F32.Inst.inst Exp2.F32.Inst.inst

end Mathri.Pow.F32.Inst
