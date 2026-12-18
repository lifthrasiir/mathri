/-
`mathri_acos_in`, `mathri_atan_in` and `mathri_asin_in`, the enclosures of the binary64 `acos`,
`atan` and `asin` under the axioms `Mathri.TMD.acos_in_tmd`, `atan_in_tmd` and `asin_in_tmd`
(`Mathri.Atan.acos64InFn_spec`, `atan64InFn_spec`, `asin64InFn_spec`): the fast paths and the data
of `cr` (`Mathri.Atan.F64.CR.Inst`), and the accurate paths with the truncating output
(`acos_accurate_in`, `atan_accurate_in`, `asin_accurate_in`), with FMA in the fast path, and
without (`…NoFma`).
-/
module

public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atan.F64.IN.Spec
public import Mathri.Atan.F64.IN.SpecAtan
public import Mathri.Atan.F64.IN.SpecAsin
public import Mathri.Atan.F64.IN.LinAcc
public import Mathri.Atan.F64.IN.LinAtan
public import Mathri.Atan.F64.IN.LinAsin

@[expose] public section

namespace Mathri.Atan.F64.IN.Inst

open Mathri.IR Mathri.Atan Mathri.F64

/-- The accurate path, built once and shared by both programs. -/
def acosBody : Exp [.u64] .f64 := acosAccInIR CR.AccData.D [.u64]

theorem acosCall_ir : ArcAccIR (CR.Inst.accCall "acos_accurate_in" acosBody) (acosAccInF CR.AccData.D) :=
  arc_call_ir _ _ _

theorem accIn : Acos64InAccSpec (acosAccInF CR.AccData.D) := fun x hx hlo hhi =>
  acosAccInF_spec CR.AccData.inst CR.Inst.lin x hx hlo hhi

/-- `mathri_acos_in` with FMA (square-root fast path). -/
def acos_in : CertifiedAcosIn where
  fn := ⟨"mathri_acos_in", acos64SqInIR true (CR.Inst.accCall "acos_accurate_in" acosBody)⟩
  theorem_ := "Mathri.Atan.F64.IN.Inst.acos_in"
  sound := by
    rw [acos64SqInIR_run true acosCall_ir _]
    exact acos64SqInF_spec accIn

/-- `mathri_acos_in` without FMA (square-root fast path). -/
def acos_inNoFma : CertifiedAcosIn where
  fn := ⟨"mathri_acos_in", acos64SqInIR false (CR.Inst.accCall "acos_accurate_in" acosBody)⟩
  theorem_ := "Mathri.Atan.F64.IN.Inst.acos_inNoFma"
  sound := by
    rw [acos64SqInIR_run false acosCall_ir _]
    exact acos64SqInF_spec accIn

/-! ## `atan` -/

/-- The accurate path of `atan_in`, built once and shared by both programs. -/
def atanBody : Exp [.u64] .f64 := atanAccInIR CR.AccData.D [.u64]

theorem atanCall_ir : ArcAccIR (CR.Inst.accCall "atan_accurate_in" atanBody) (atanAccInF CR.AccData.D) :=
  arc_call_ir _ _ _

theorem accInAtan : Atan64InAccSpec (atanAccInF CR.AccData.D) := fun x hx hlo hhi =>
  atanAccInF_spec CR.AccData.inst CR.Inst.lin x hx hlo hhi

/-- `mathri_atan_in` with FMA. -/
def atan_in : CertifiedAtanIn where
  fn := atan64InFn true CR.FastData.W (CR.Inst.accCall "atan_accurate_in" atanBody) "mathri_atan_in"
  theorem_ := "Mathri.Atan.F64.IN.Inst.atan_in"
  sound := atan64InFn_spec CR.FastData.inst atanCall_ir accInAtan _

/-- `mathri_atan_in` without FMA. -/
def atan_inNoFma : CertifiedAtanIn where
  fn := atan64InFn false CR.FastData.W (CR.Inst.accCall "atan_accurate_in" atanBody) "mathri_atan_in"
  theorem_ := "Mathri.Atan.F64.IN.Inst.atan_inNoFma"
  sound := atan64InFn_spec CR.FastData.inst atanCall_ir accInAtan _

/-! ## `asin` -/

/-- The accurate path of `asin_in`, built once and shared by both programs. -/
def asinBody : Exp [.u64] .f64 := asinAccInIR CR.AccData.D [.u64]

theorem asinCall_ir : ArcAccIR (CR.Inst.accCall "asin_accurate_in" asinBody) (asinAccInF CR.AccData.D) :=
  arc_call_ir _ _ _

theorem accInAsin : Asin64InAccSpec (asinAccInF CR.AccData.D) := fun x hx hlo hhi =>
  asinAccInF_spec CR.AccData.inst CR.Inst.lin x hx hlo hhi

/-- `mathri_asin_in` with FMA (square-root fast path). -/
def asin_in : CertifiedAsinIn where
  fn := ⟨"mathri_asin_in", asin64SqInIR true (CR.Inst.accCall "asin_accurate_in" asinBody)⟩
  theorem_ := "Mathri.Atan.F64.IN.Inst.asin_in"
  sound := by
    rw [asin64SqInIR_run true asinCall_ir _]
    exact asin64SqInF_spec accInAsin

/-- `mathri_asin_in` without FMA (square-root fast path). -/
def asin_inNoFma : CertifiedAsinIn where
  fn := ⟨"mathri_asin_in", asin64SqInIR false (CR.Inst.accCall "asin_accurate_in" asinBody)⟩
  theorem_ := "Mathri.Atan.F64.IN.Inst.asin_inNoFma"
  sound := by
    rw [asin64SqInIR_run false asinCall_ir _]
    exact asin64SqInF_spec accInAsin

end Mathri.Atan.F64.IN.Inst
