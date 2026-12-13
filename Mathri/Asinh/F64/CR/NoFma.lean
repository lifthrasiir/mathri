/-
The FMA-free variants of the binary64 `asinh_cr`, `acosh_cr` and `atanh_cr`
(`Mathri.Asinh.F64.CR.Inst`): each runs its accurate path alone, on integers, behind its shell
(`Mathri.Asinh.F64.CR.NoFma.AccOnly`), with the same data and under the same axiom. Without FMA the
faithful `p0` names run these too (a correctly rounded program keeps the promise of `p0`).
-/
module

public import Mathri.Asinh.F64.CR.NoFma.AccOnly
public import Mathri.Asinh.F64.CR.Inst

@[expose] public section

namespace Mathri.Asinh.F64.CR.NoFma

open Mathri.Asinh Mathri.Log2.F64.Data

/-- `mathri_asinh_cr` without FMA: the accurate path alone. -/
def asinh_crNoFma : CertifiedAsinhCR where
  fn := nfAsFn (asAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.asinh_crNoFma"
  sound := nfAsFn_spec (asAccCall_ir _ _)
    (asAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-- `mathri_acosh_cr` without FMA: the accurate path alone. -/
def acosh_crNoFma : CertifiedAcoshCR where
  fn := nfAcFn (acCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.acosh_crNoFma"
  sound := nfAcFn_spec (acCRAccCall_ir _ _)
    (acCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-- `mathri_atanh_cr` without FMA: the accurate path alone. -/
def atanh_crNoFma : CertifiedAtanhCR where
  fn := nfAtFn (atCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_atanh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.atanh_crNoFma"
  sound := nfAtFn_spec (atCRAccCall_ir _ _)
    (atCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

end Mathri.Asinh.F64.CR.NoFma
