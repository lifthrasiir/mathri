/-
The correctly rounded binary64 `atan` with FMA on the extended table: `mathri_atan_cr`, the fast
path `Mathri.Atan.atan64CRXIR` (one division-pair reduction up to `|x| < 255`) around the shared
accurate path of `Mathri.Atan.F64.CR.Inst` (axiom `Mathri.TMD.atan_tmd`). Its SPMD versions run
the same program. Without FMA, `Mathri.Atan.F64.CR.Inst.atan_crNoFma` stays.
-/
module

public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atan.F64.CR.XSpec

@[expose] public section

namespace Mathri.Atan.F64.CR.XInst

open Mathri.IR Mathri.Atan Mathri.F64 Mathri.Atan.F64.CR.Inst

/-- `mathri_atan_cr` with FMA, on the extended table: scalar and SPMD. -/
def atan_cr : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64CRXIR true FastData.W (accCall "atan_accurate" atanBody)⟩
  theorem_ := "Mathri.Atan.F64.CR.XInst.atan_cr"
  sound := by
    rw [atan64CRXIR_run FastData.W atanCall_ir _]
    exact atan64CRXF_spec FastData.inst (atanAccF_spec AccData.inst lin)

end Mathri.Atan.F64.CR.XInst
