/-
The correctly rounded binary64 `asinh`: `mathri_asinh_cr`, the fast path (`Mathri.Asinh.F64.CR.Fn`
on the kernel words of the binary64 `log2`, `Mathri.Log2.F64.Data`) around the accurate path
(`Mathri.Asinh.F64.CR.LinAcc`, on the data of `log2`'s accurate kernel and of `atan`'s square root,
`Mathri.Atan.F64.CR.AccData`), under the axiom `Mathri.TMD.asinh_tmd`; and `mathri_acosh_cr`, the
same with `√(x² - 1)` (`Mathri.Asinh.F64.CR.AcoshFn`, `AcoshLinAcc`), under `Mathri.TMD.acosh_tmd`.
The programs need FMA.
-/
import Mathri.Asinh.F64.CR.LinAcc
import Mathri.Log2.F64.Inst
import Mathri.Atan.F64.CR.Inst
import Mathri.Asinh.F64.CR.AcoshLinAcc
import Mathri.Asinh.F64.CR.AcoshSpec

namespace Mathri.Asinh.F64.CR.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The correctly rounded function. -/
def asinh_cr : CertifiedAsinhCR where
  fn := asinhCRFn W (asAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Inst.asinh_cr"
  sound := asinhCRFn_spec Mathri.Log2.F64.Inst.inst (asAccCall_ir _ _)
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
  fn := acCRFn W (acCRAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Inst.acosh_cr"
  sound := acCRFn_spec Mathri.Log2.F64.Inst.inst (acCRAccCall_ir _ _)
    (acCRAccCall_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
      Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin) _

end Mathri.Asinh.F64.CR.Inst
