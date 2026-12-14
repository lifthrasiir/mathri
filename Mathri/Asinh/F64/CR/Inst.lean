/-
The correctly rounded binary64 `asinh`: `mathri_asinh_cr`, the fast path (`Mathri.Asinh.F64.CR.Fn`
on the kernel words of the binary64 `log2`, `Mathri.Log2.F64.Data`) around the accurate path
(`Mathri.Asinh.F64.CR.LinAcc`, on the data of `log2`'s accurate kernel and of `atan`'s square root,
`Mathri.Atan.F64.CR.AccData`), under the axiom `Mathri.TMD.asinh_tmd`; and `mathri_acosh_cr`, the
same with `√(x² - 1)` (`Mathri.Asinh.F64.CR.AcoshFn`, `AcoshLinAcc`), under `Mathri.TMD.acosh_tmd`;
and `mathri_atanh_cr` (`Mathri.Asinh.F64.CR.AtanhFn`, `AtanhLinAcc`), under `Mathri.TMD.atanh_tmd`.
These run with FMA (`nf = false`); `Mathri.Asinh.F64.CR.NoFma` runs the same programs without it.
-/
module

import Mathri.Asinh.F64.CR.LinAcc
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F64.CR.Inst
public import Mathri.Asinh.F64.CR.AcoshLinAcc
public import Mathri.Asinh.F64.CR.AcoshSpec
public import Mathri.Asinh.F64.CR.AtanhLinAcc

@[expose] public section

namespace Mathri.Asinh.F64.CR.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The correctly rounded function. -/
def asinh_cr : CertifiedAsinhCR where
  fn := asinhCRFn false W (asAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Inst.asinh_cr"
  sound := asinhCRFn_spec false Mathri.Log2.F64.Inst.inst (asAccCall_ir _ _)
    (asAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

end Mathri.Asinh.F64.CR.Inst

namespace Mathri.Asinh.F64.CR.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The correctly rounded binary64 `acosh`: `mathri_acosh_cr`, the fast path
(`Mathri.Asinh.F64.CR.AcoshFn`, `acosh_p0`'s double-double) around the accurate path
(`Mathri.Asinh.F64.CR.AcoshLinAcc`, as `asinh`'s with `√(x² - 1)`), under the axiom
`Mathri.TMD.acosh_tmd`. The program needs FMA. -/
def acosh_cr : CertifiedAcoshCR where
  fn := acCRFn false W (acCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Inst.acosh_cr"
  sound := acCRFn_spec false Mathri.Log2.F64.Inst.inst (acCRAccCall_ir _ _)
    (acCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

end Mathri.Asinh.F64.CR.Inst

namespace Mathri.Asinh.F64.CR.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The correctly rounded binary64 `atanh`: `mathri_atanh_cr`, the fast path
(`Mathri.Asinh.F64.CR.AtanhFn`, `asinh_cr`'s `log` of `(1 + |x|)/(1 - |x|)` halved) around the accurate
path (`Mathri.Asinh.F64.CR.AtanhLinAcc`, `asinh`'s kernel on `(1 + |x|)/(1 - |x|)` with `atan`'s
reciprocal), under the axiom `Mathri.TMD.atanh_tmd`. The program needs FMA. -/
def atanh_cr : CertifiedAtanhCR where
  fn := atanhCRFn false W (atCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_atanh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Inst.atanh_cr"
  sound := atanhCRFn_spec false Mathri.Log2.F64.Inst.inst (atCRAccCall_ir _ _)
    (atCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

end Mathri.Asinh.F64.CR.Inst
