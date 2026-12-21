/-
The correctly rounded binary32 powers with FMA: `mathri_powf_cr`, `mathri_pownf_cr` and
`mathri_powrf_cr` on targets with hardware FMA, correctly rounded in round-to-nearest under the
axioms of `Mathri.Pow.F32.Inst` (`Mathri.TMD.powf_tmd`, and `Mathri.TMD.pownf_tmd` for `pownf`).
The program of `Mathri.Pow.F32.Inst` with the core of `Mathri.Pow.pgMag`: one FMA per step of the
logarithm and of the exponential, the Ziv test and the accurate path unchanged. The directed modes
run the interval version (`Mathri.Pow.F32.IN.Inst`), as for the FMA-free programs.
-/
module

public import Mathri.Pow.F32.CR.Fma.SpecN
public import Mathri.Pow.F32.CR.Fma.Log
public import Mathri.Pow.F32.Inst

@[expose] public section

namespace Mathri.Pow.F32.CR.Fma.Inst

open Mathri.Pow Mathri.IR

/-- The core with the correctly rounded tail and FMA. -/
def magCR {Γ : List Ty} (ax : Exp Γ .u32) (yd : Exp Γ .f64) : Exp Γ .u32 :=
  pgCallIR "powf_core_cr_fma" (pgLogIR Log2.F32.Inst.W) Exp2.F32.Inst.W
    (pwTailCRIR Log2.F64.Data.D Exp2.F64.Data.D) ax yd

theorem magCR_ok : PwMagOK magCR
    (pgMag (pgLog Log2.F32.Inst.W) (pgE Exp2.F32.Inst.W)
      (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) :=
  pgCallIR_ok _ (pgLogIR_ok _) _ (pwTailCR_ok _ _)

def powf_cr : CertifiedPowfCR where
  fn := ⟨"mathri_powf_cr", powfQIRG "powf_cr_slow_fma" magCR⟩
  theorem_ := "Mathri.Pow.F32.CR.Fma.Inst.powf_cr"
  sound := by
    have h : (⟨"mathri_powf_cr", powfQIRG "powf_cr_slow_fma" magCR⟩ : Fn2).run =
        powfG (pgMag (pgLog Log2.F32.Inst.W) (pgE Exp2.F32.Inst.W)
          (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) := by
      rw [← powfQG_eq]
      exact funext fun x => funext fun y => powfQIRG_eval _ magCR_ok x y
    rw [h]
    exact Mathri.Pow.powf_cr_fma (pgLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst
      Log2.F64.Inst.inst Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK
      Exp2.F64.Inst.linOK

def pownf_cr : CertifiedPownfCR where
  fn := ⟨"mathri_pownf_cr", pownfQIRG "pownf_cr_slow_fma" magCR⟩
  theorem_ := "Mathri.Pow.F32.CR.Fma.Inst.pownf_cr"
  sound := by
    have h : (⟨"mathri_pownf_cr", pownfQIRG "pownf_cr_slow_fma" magCR⟩ : Fn2N).run =
        pownfG (pgMag (pgLog Log2.F32.Inst.W) (pgE Exp2.F32.Inst.W)
          (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) := by
      rw [← pownfQG_eq]
      exact funext fun x => funext fun n => pownfQIRG_eval _ magCR_ok x n
    rw [h]
    exact Mathri.Pow.pownf_cr_fma (pgLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst
      Log2.F64.Inst.inst Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK
      Exp2.F64.Inst.linOK

def powrf_cr : CertifiedPowrfCR where
  fn := ⟨"mathri_powrf_cr", powrfQIRG "powrf_cr_slow_fma" magCR⟩
  theorem_ := "Mathri.Pow.F32.CR.Fma.Inst.powrf_cr"
  sound := by
    have h : (⟨"mathri_powrf_cr", powrfQIRG "powrf_cr_slow_fma" magCR⟩ : Fn2).run =
        powrfG (pgMag (pgLog Log2.F32.Inst.W) (pgE Exp2.F32.Inst.W)
          (pwTailCR Log2.F64.Data.D Exp2.F64.Data.D)) := by
      rw [← powrfQG_eq]
      exact funext fun x => funext fun y => powrfQIRG_eval _ magCR_ok x y
    rw [h]
    exact Mathri.Pow.powrf_cr_fma (pgLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst
      Log2.F64.Inst.inst Log2.F64.Inst.accOK Log2.F64.Inst.linOK Exp2.F64.Inst.dataOK
      Exp2.F64.Inst.linOK

end Mathri.Pow.F32.CR.Fma.Inst
