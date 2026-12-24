/-
The correctly rounded binary64 `atan` with FMA in two stages: `mathri_atan_cr`, the first stage
`Mathri.Atan.a64KZ` with its test after the result, the accurate path of `Mathri.Atan.F64.CR.Inst`
(axiom `Mathri.TMD.atan_tmd`) when the test fails, and the program of `Mathri.Atan.F64.CR.XInst`
outside `2^-27 ≤ |x| < 255`. Scalar: the SPMD versions run `XInst.atan_cr`.
-/
module

public import Mathri.Atan.F64.CR.XInst
public import Mathri.Atan.F64.CR.ZSpec

@[expose] public section

namespace Mathri.Atan.F64.CR.ZInst

open Mathri.IR Mathri.Atan Mathri.F64 Mathri.Atan.F64.CR.Inst

/-- The program outside the first stage's range. -/
def atanRest : Exp [.f64] .f64 := atan64CRXIR true FastData.W (accCall "atan_accurate" atanBody)

/-- `mathri_atan_cr` with FMA, in two stages. -/
def atan_cr : CertifiedAtanCR where
  fn := ⟨"mathri_atan_cr", atan64ZIR FastData.W (accCall "atan_accurate" atanBody) atanRest⟩
  theorem_ := "Mathri.Atan.F64.CR.ZInst.atan_cr"
  sound := by
    rw [atan64ZIR_run FastData.W atanCall_ir atanRest _]
    exact atan64ZF_spec FastData.inst XInst.atan_cr.sound (atanAccF_spec AccData.inst lin)

end Mathri.Atan.F64.CR.ZInst
