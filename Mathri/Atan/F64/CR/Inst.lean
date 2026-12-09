/-
The correctly rounded binary64 `atan`, `asin` and `acos`: `mathri_<f>_cr`, the fast paths
(`Mathri.Atan.F64.CR.Fn` on the words of `Mathri.Atan.F64.CR.FastData`) around the accurate paths
(`Mathri.Atan.F64.CR.Lin*` on the data of `Mathri.Atan.F64.CR.AccData`), with the axioms
`Mathri.TMD.atan_tmd`, `asin_tmd` and `acos_tmd`. The `_spmd` programs, run by the SPMD versions, have one core in the fast
path. The programs have no FMA.
-/
import Mathri.Atan.F64.CR.AccCall
import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.FastData
import Mathri.Atan.F64.CR.FastSpecAcos
import Mathri.Atan.F64.CR.FastSpecAsin
import Mathri.Atan.F64.CR.FastSpecAtan

namespace Mathri.Atan.F64.CR.Inst

open Mathri.Atan Mathri.F64

/-- The accurate paths' data fit their word programs. -/
theorem lin : ArcLinOK AccData.D = true := by decide +kernel

def atan_cr : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRIR FastData.W (atanAccCall AccData.D)⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.atan_cr"
  sound := by
    rw [atan64CRIR_run FastData.W (atanAccCall_ir AccData.D)]
    exact atan64CRF_spec FastData.inst (atanAccF_spec AccData.inst lin)

def asin_cr : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asin64CRIR FastData.W (asinAccCall AccData.D)⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.asin_cr"
  sound := by
    rw [asin64CRIR_run FastData.W (asinAccCall_ir AccData.D)]
    exact asin64CRF_spec FastData.inst (asinAccF_spec AccData.inst lin)

def acos_cr : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acos64CRIR FastData.W (acosAccCall AccData.D)⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.acos_cr"
  sound := by
    rw [acos64CRIR_run FastData.W (acosAccCall_ir AccData.D)]
    exact acos64CRF_spec FastData.inst (acosAccF_spec AccData.inst lin)

/-- `mathri_atan_cr` for the SPMD versions: one core in the fast path. -/
def atan_cr_spmd : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRIR FastData.W (atanAccCall AccData.D) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.atan_cr_spmd"
  sound := by
    rw [atan64CRIR_run FastData.W (atanAccCall_ir AccData.D) _ true]
    exact atan64CRF_spec FastData.inst (atanAccF_spec AccData.inst lin)

/-- `mathri_asin_cr` for the SPMD versions: one core in the fast path. -/
def asin_cr_spmd : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asin64CRIR FastData.W (asinAccCall AccData.D) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.asin_cr_spmd"
  sound := by
    rw [asin64CRIR_run FastData.W (asinAccCall_ir AccData.D) _ true]
    exact asin64CRF_spec FastData.inst (asinAccF_spec AccData.inst lin)

/-- `mathri_acos_cr` for the SPMD versions: one core in the fast path. -/
def acos_cr_spmd : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acos64CRIR FastData.W (acosAccCall AccData.D) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.acos_cr_spmd"
  sound := by
    rw [acos64CRIR_run FastData.W (acosAccCall_ir AccData.D) _ true]
    exact acos64CRF_spec FastData.inst (acosAccF_spec AccData.inst lin)

end Mathri.Atan.F64.CR.Inst
