/-
The correctly rounded binary64 `atan`, `asin` and `acos`: `mathri_<f>_cr`, the fast paths
(`Mathri.Atan.F64.CR.Fn` on the words of `Mathri.Atan.F64.CR.FastData`) around the accurate paths
(`Mathri.Atan.F64.CR.Lin*` on the data of `Mathri.Atan.F64.CR.AccData`), with the axioms
`Mathri.TMD.atan_tmd`, `asin_tmd` and `acos_tmd`: with FMA in the reductions, and without
(`…NoFma`), each with the program its SPMD versions run (`…_spmd`, one core in the fast path).
-/
module

public import Mathri.Atan.F64.CR.AccCall
public import Mathri.Atan.F64.CR.AccData
public import Mathri.Atan.F64.CR.FastData
public import Mathri.Atan.F64.CR.FastSpecAcos
public import Mathri.Atan.F64.CR.FastSpecAsin
public import Mathri.Atan.F64.CR.FastSpecAtan

@[expose] public section

namespace Mathri.Atan.F64.CR.Inst

open Mathri.IR Mathri.Atan Mathri.F64

/-- The accurate paths' data fit their word programs. -/
theorem lin : ArcLinOK AccData.D = true := by decide +kernel

/-! The accurate paths, each built once (a constant) and shared by the four programs of its
function: scalar and SPMD, with and without FMA. Built inside each program, a body is rebuilt
for each, and the emitter holds every copy. -/

def atanBody : Exp [.u64] .f64 := atanAccIR AccData.D [.u64]
def asinBody : Exp [.u64] .f64 := asinAccIR AccData.D [.u64]
def acosBody : Exp [.u64] .f64 := acosAccIR AccData.D [.u64]

/-- The cold call of a shared body on the word on top of the context. -/
def accCall (name : String) (body : Exp [.u64] .f64) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) name .cold body (.tcons (v# 0) .tnil)

theorem atanCall_ir : ArcAccIR (accCall "atan_accurate" atanBody) (atanAccF AccData.D) :=
  arc_call_ir _ _ _
theorem asinCall_ir : ArcAccIR (accCall "asin_accurate" asinBody) (asinAccF AccData.D) :=
  arc_call_ir _ _ _
theorem acosCall_ir : ArcAccIR (accCall "acos_accurate" acosBody) (acosAccF AccData.D) :=
  arc_call_ir _ _ _

/-- `mathri_atan_cr` with FMA: the scalar program. -/
def atan_cr : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRIR true FastData.W (accCall "atan_accurate" atanBody) false⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.atan_cr"
  sound := by
    rw [atan64CRIR_run FastData.W atanCall_ir _ false]
    exact atan64CRF_spec FastData.inst (atanAccF_spec AccData.inst lin)

/-- `mathri_atan_cr` with FMA: the program of the SPMD versions (one core in the fast path). -/
def atan_cr_spmd : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRIR true FastData.W (accCall "atan_accurate" atanBody) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.atan_cr_spmd"
  sound := by
    rw [atan64CRIR_run FastData.W atanCall_ir _ true]
    exact atan64CRF_spec FastData.inst (atanAccF_spec AccData.inst lin)

/-- `mathri_atan_cr` without FMA: the scalar program. -/
def atan_crNoFma : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRIR false FastData.W (accCall "atan_accurate" atanBody) false⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.atan_crNoFma"
  sound := by
    rw [atan64CRIR_run FastData.W atanCall_ir _ false]
    exact atan64CRF_spec FastData.inst (atanAccF_spec AccData.inst lin)

/-- `mathri_atan_cr` without FMA: the program of the SPMD versions (one core in the fast path). -/
def atan_crNoFma_spmd : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRIR false FastData.W (accCall "atan_accurate" atanBody) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.atan_crNoFma_spmd"
  sound := by
    rw [atan64CRIR_run FastData.W atanCall_ir _ true]
    exact atan64CRF_spec FastData.inst (atanAccF_spec AccData.inst lin)

/-- `mathri_asin_cr` with FMA: the scalar program. -/
def asin_cr : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asin64CRIR true FastData.W (accCall "asin_accurate" asinBody) false⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.asin_cr"
  sound := by
    rw [asin64CRIR_run FastData.W asinCall_ir _ false]
    exact asin64CRF_spec FastData.inst (asinAccF_spec AccData.inst lin)

/-- `mathri_asin_cr` with FMA: the program of the SPMD versions (one core in the fast path). -/
def asin_cr_spmd : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asin64CRIR true FastData.W (accCall "asin_accurate" asinBody) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.asin_cr_spmd"
  sound := by
    rw [asin64CRIR_run FastData.W asinCall_ir _ true]
    exact asin64CRF_spec FastData.inst (asinAccF_spec AccData.inst lin)

/-- `mathri_asin_cr` without FMA: the scalar program. -/
def asin_crNoFma : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asin64CRIR false FastData.W (accCall "asin_accurate" asinBody) false⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.asin_crNoFma"
  sound := by
    rw [asin64CRIR_run FastData.W asinCall_ir _ false]
    exact asin64CRF_spec FastData.inst (asinAccF_spec AccData.inst lin)

/-- `mathri_asin_cr` without FMA: the program of the SPMD versions (one core in the fast path). -/
def asin_crNoFma_spmd : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asin64CRIR false FastData.W (accCall "asin_accurate" asinBody) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.asin_crNoFma_spmd"
  sound := by
    rw [asin64CRIR_run FastData.W asinCall_ir _ true]
    exact asin64CRF_spec FastData.inst (asinAccF_spec AccData.inst lin)

/-- `mathri_acos_cr` with FMA: the scalar program. -/
def acos_cr : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acos64CRIR true FastData.W (accCall "acos_accurate" acosBody) false⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.acos_cr"
  sound := by
    rw [acos64CRIR_run FastData.W acosCall_ir _ false]
    exact acos64CRF_spec FastData.inst (acosAccF_spec AccData.inst lin)

/-- `mathri_acos_cr` with FMA: the program of the SPMD versions (one core in the fast path). -/
def acos_cr_spmd : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acos64CRIR true FastData.W (accCall "acos_accurate" acosBody) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.acos_cr_spmd"
  sound := by
    rw [acos64CRIR_run FastData.W acosCall_ir _ true]
    exact acos64CRF_spec FastData.inst (acosAccF_spec AccData.inst lin)

/-- `mathri_acos_cr` without FMA: the scalar program. -/
def acos_crNoFma : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acos64CRIR false FastData.W (accCall "acos_accurate" acosBody) false⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.acos_crNoFma"
  sound := by
    rw [acos64CRIR_run FastData.W acosCall_ir _ false]
    exact acos64CRF_spec FastData.inst (acosAccF_spec AccData.inst lin)

/-- `mathri_acos_cr` without FMA: the program of the SPMD versions (one core in the fast path). -/
def acos_crNoFma_spmd : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acos64CRIR false FastData.W (accCall "acos_accurate" acosBody) true⟩
  theorem_ := "Mathri.Atan.F64.CR.Inst.acos_crNoFma_spmd"
  sound := by
    rw [acos64CRIR_run FastData.W acosCall_ir _ true]
    exact acos64CRF_spec FastData.inst (acosAccF_spec AccData.inst lin)

end Mathri.Atan.F64.CR.Inst
