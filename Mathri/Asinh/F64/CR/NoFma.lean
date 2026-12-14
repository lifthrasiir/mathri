/-
The FMA-free variants of the binary64 `asinh_cr`, `acosh_cr` and `atanh_cr`
(`Mathri.Asinh.F64.CR.Inst`): the same programs with `nf`, whose reductions run on Dekker's
products (`Mathri.F64.fmsN`, `resN`, `fnmaN`) and whose Ziv test is `Mathri.Asinh.asnZiv`
(`Mathri.Asinh.F64.CR.NoFma.Ziv`), with the same data and under the same axioms. Without FMA the
faithful `p0` names run these too (a correctly rounded program keeps the promise of `p0`).
-/
module

public import Mathri.Asinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Asinh.F64.CR.NoFma

open Mathri.Asinh Mathri.Log2.F64.Data

/-- `mathri_asinh_cr` without FMA. -/
def asinh_crNoFma : CertifiedAsinhCR where
  fn := asinhCRFn true W (asAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.asinh_crNoFma"
  sound := asinhCRFn_spec true Mathri.Log2.F64.Inst.inst (asAccCall_ir _ _)
    (asAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-- `mathri_acosh_cr` without FMA. -/
def acosh_crNoFma : CertifiedAcoshCR where
  fn := acCRFn true W (acCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.acosh_crNoFma"
  sound := acCRFn_spec true Mathri.Log2.F64.Inst.inst (acCRAccCall_ir _ _)
    (acCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-- `mathri_atanh_cr` without FMA. -/
def atanh_crNoFma : CertifiedAtanhCR where
  fn := atanhCRFn true W (atCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_atanh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.atanh_crNoFma"
  sound := atanhCRFn_spec true Mathri.Log2.F64.Inst.inst (atCRAccCall_ir _ _)
    (atCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

end Mathri.Asinh.F64.CR.NoFma
