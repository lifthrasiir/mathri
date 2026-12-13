/-
The binary32 powers (`Mathri.Pow.F32.Fn`) on the kernel of `log2f` (`Mathri.Log2.F32.Inst`) and the
core of `exp2f` (`Mathri.Exp2.F32.Inst`): `mathri_powf_p0`, `mathri_pownf_p0` and
`mathri_powrf_p0`, faithful with no axiom; `mathri_powf_cr`, `mathri_pownf_cr` and
`mathri_powrf_cr`, correctly rounded with the axiom `Mathri.TMD.powf_tmd` (and
`Mathri.TMD.pownf_tmd` for `pownf`): Ziv's test, then the accurate path of
`Mathri.Pow.F32.CR.LinAcc` on the data of the binary64 `log2` and `exp2`.
-/
module

public import Mathri.Pow.F32.P0.Spec
public import Mathri.Pow.F32.CR.SpecN
public import Mathri.Log2.F32.Inst
public import Mathri.Exp2.F32.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Pow.F32.Inst

open Mathri.Pow Mathri.IR

/-- The core with the faithful tail. -/
def magP0 {Γ : List Ty} (ax : Exp Γ .u32) (yd : Exp Γ .f64) : Exp Γ .u32 :=
  pwCallIR "powf_core" (Mathri.Log2.l2KerIR Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0IR ax yd

theorem magP0_ok : PwMagOK magP0 (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0) :=
  pwCallIR_ok _ (l2KerIR_ok _) _ (pwTailP0_ok _)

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

/-- The core with the correctly rounded tail. -/
def magCR {Γ : List Ty} (ax : Exp Γ .u32) (yd : Exp Γ .f64) : Exp Γ .u32 :=
  pwCallIR "powf_core_cr" (Mathri.Log2.l2KerIR Log2.F32.Inst.W) Exp2.F32.Inst.W
    (pwTailCRIR Log2.F64.Data.D Exp2.F64.Data.D) ax yd

theorem magCR_ok : PwMagOK magCR
    (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W
      (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) :=
  pwCallIR_ok _ (l2KerIR_ok _) _ (pwTailCR_ok _ _)

def powf_cr : CertifiedPowfCR where
  fn := ⟨"mathri_powf_cr", powfIR magCR⟩
  theorem_ := "Mathri.Pow.F32.Inst.powf_cr"
  sound := by
    have h : (⟨"mathri_powf_cr", powfIR magCR⟩ : Fn2).run =
        powfG (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W
          (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) :=
      funext fun x => funext fun y => powfIR_eval magCR_ok x y
    rw [h]
    exact Mathri.Pow.powf_cr Log2.F32.Inst.inst Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK Exp2.F64.Inst.linOK

def pownf_cr : CertifiedPownfCR where
  fn := ⟨"mathri_pownf_cr", pownfIR magCR⟩
  theorem_ := "Mathri.Pow.F32.Inst.pownf_cr"
  sound := by
    have h : (⟨"mathri_pownf_cr", pownfIR magCR⟩ : Fn2N).run =
        pownfG (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W
          (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) :=
      funext fun x => funext fun n => pownfIR_eval magCR_ok x n
    rw [h]
    exact Mathri.Pow.pownf_cr Log2.F32.Inst.inst Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK Exp2.F64.Inst.linOK

def powrf_cr : CertifiedPowrfCR where
  fn := ⟨"mathri_powrf_cr", powrfIR magCR⟩
  theorem_ := "Mathri.Pow.F32.Inst.powrf_cr"
  sound := by
    have h : (⟨"mathri_powrf_cr", powrfIR magCR⟩ : Fn2).run =
        powrfG (pwMag (Mathri.Log2.l2KerF Log2.F32.Inst.W) Exp2.F32.Inst.W
          (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) :=
      funext fun x => funext fun y => powrfIR_eval magCR_ok x y
    rw [h]
    exact Mathri.Pow.powrf_cr Log2.F32.Inst.inst Exp2.F32.Inst.inst Log2.F64.Inst.inst
      Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK Exp2.F64.Inst.linOK

end Mathri.Pow.F32.Inst
