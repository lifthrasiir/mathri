/-
The FMA-free variants of the binary64 `asinh_cr`, `acosh_cr` and `atanh_cr`:

* `asinh_crNoFma` and the others: the rounding test on the kernel of `Mathri.Asinh.F64.NoFma.Near`, with
  `x` itself for the tiny inputs of `asinh` and `atanh` (`tinyCrFn`), in front of
* `asinh_base2NoFma` and the others: the programs of `Mathri.Asinh.F64.CR.Inst` with `nf`, whose
  reductions run on Dekker's products (`Mathri.F64.fmsN`, `resN`, `fnmaN`) and whose Ziv test is
  `Mathri.Asinh.asnZiv` (`Mathri.Asinh.F64.CR.NoFma.Ziv`), under the axioms of their accurate paths.

The faithful `p0` names have their own FMA-free programs (`Mathri.Asinh.F64.P0.NoFma`).
-/
module

public import Mathri.Asinh.F64.CR.Inst
public import Mathri.Asinh.F64.CR.TinyFn
public import Mathri.Asinh.F64.NoFma.Fn

@[expose] public section

namespace Mathri.Asinh.F64.CR.NoFma

open Mathri.Asinh Mathri.Log2.F64.Data

/-- `asinh` on `log2`'s kernel. -/
def asinh_base2NoFma : CertifiedAsinhCR where
  fn := asinhCRFn true W (asAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_cr_base2"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.asinh_base2NoFma"
  sound := asinhCRFn_spec true Mathri.Log2.F64.Inst.inst (asAccCall_ir _ _)
    (asAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-- `acosh` on `log2`'s kernel. -/
def acosh_base2NoFma : CertifiedAcoshCR where
  fn := acCRFn true W (acCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_cr_base2"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.acosh_base2NoFma"
  sound := acCRFn_spec true Mathri.Log2.F64.Inst.inst (acCRAccCall_ir _ _)
    (acCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-- `atanh` on `log2`'s kernel. -/
def atanh_base2NoFma : CertifiedAtanhCR where
  fn := atanhCRFn true W (atCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_atanh_cr_base2"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.atanh_base2NoFma"
  sound := atanhCRFn_spec true Mathri.Log2.F64.Inst.inst (atCRAccCall_ir _ _)
    (atCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
      Mathri.Log2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

/-! ## On the kernel of `Near` -/

/-- `mathri_asinh_cr` without FMA. -/
def asinh_crNoFma : CertifiedAsinhCR where
  fn := tinyCrFn wT26 (asnCrFn asinh_base2NoFma.fn "asinh_slow_nf" "") "mathri_asinh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.asinh_crNoFma"
  sound := tinyCrFn_asinh (asnCrFn_spec asinh_base2NoFma.sound _ _) _

/-- `mathri_acosh_cr` without FMA. -/
def acosh_crNoFma : CertifiedAcoshCR where
  fn := acnCrFn acosh_base2NoFma.fn "acosh_slow_nf" "mathri_acosh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.acosh_crNoFma"
  sound := acnCrFn_spec acosh_base2NoFma.sound _ _

/-- `mathri_atanh_cr` without FMA. -/
def atanh_crNoFma : CertifiedAtanhCR where
  fn := tinyCrFn wT27 (atnCrFn atanh_base2NoFma.fn "atanh_slow_nf" "") "mathri_atanh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.NoFma.atanh_crNoFma"
  sound := tinyCrFn_atanh (atnCrFn_spec atanh_base2NoFma.sound _ _) _

end Mathri.Asinh.F64.CR.NoFma
