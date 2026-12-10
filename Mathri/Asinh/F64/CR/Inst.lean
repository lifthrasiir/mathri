/-
The correctly rounded binary64 `asinh`: `mathri_asinh_cr`, the fast path (`Mathri.Asinh.F64.CR.Fn`
on the kernel words of the binary64 `log2`, `Mathri.Log2.F64.Data`) around the accurate path
(`Mathri.Asinh.F64.CR.LinAcc`, on the data of `log2`'s accurate kernel and of `atan`'s square root,
`Mathri.Atan.F64.CR.AccData`), under the axiom `Mathri.TMD.asinh_tmd`. The program needs FMA.
-/
import Mathri.Asinh.F64.CR.LinAcc
import Mathri.Log2.F64.Inst
import Mathri.Atan.F64.CR.Inst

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
