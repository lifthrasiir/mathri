/-
The binary64 `asinh`, `acosh` and `atanh` (`Mathri.Asinh.F64.Fn`, `AcoshFn`, `AtanhFn`):
`mathri_asinh_p0`, `mathri_acosh_p0` and `mathri_atanh_p0`, faithful with no axiom
(`asinh64F_faithful`, `acosh64F_faithful`, `atanh64F_faithful`), on the kernel data of the binary64
`log2` (`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`): `asinh` and `atanh` on the kernel of
`log2_p0` (`Mathri.Log1p.lnAddP`); `acosh` too below `2^25`, and on the kernel of `log2_cr`
(`Mathri.Asinh.lnAddF`) in its large branch `log x + log 2`, which needs that accuracy. The
programs need FMA.
-/
module

import Mathri.Asinh.F64.Spec
public import Mathri.Log1p.F64.P0.LnAddP
public import Mathri.Log2.F64.Inst
public import Mathri.Asinh.F64.AcoshSpec
public import Mathri.Asinh.F64.AtanhSpec

@[expose] public section

namespace Mathri.Asinh.F64.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The faithful function. -/
def asinh_p0 : CertifiedAsinh where
  fn := asinh64Fn (Mathri.Log1p.lnAddPIR W) "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.asinh_p0"
  sound := by
    rw [show (asinh64Fn (Mathri.Log1p.lnAddPIR W) "mathri_asinh_p0").run =
        asinh64F (Mathri.Log1p.lnAddP W) from
      funext (asinh64Fn_run (Mathri.Log1p.lnAddPIR_ok W) _)]
    exact asinh64F_faithful
      (Mathri.Log1p.lnAddP_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)

/-- The faithful binary64 `acosh` (`Mathri.Asinh.F64.AcoshFn`, `Mathri.Asinh.acosh64F_faithful`). -/
def acosh_p0 : CertifiedAcosh where
  fn := acosh64Fn (Mathri.Log1p.lnAddPIR W) W "mathri_acosh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.acosh_p0"
  sound := by
    rw [show (acosh64Fn (Mathri.Log1p.lnAddPIR W) W "mathri_acosh_p0").run =
        acosh64F (Mathri.Log1p.lnAddP W) W from
      funext (acosh64Fn_run (Mathri.Log1p.lnAddPIR_ok W) W _)]
    exact acosh64F_faithful
      (Mathri.Log1p.lnAddP_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      Mathri.Log2.F64.Inst.inst

/-- The faithful binary64 `atanh` (`Mathri.Asinh.F64.AtanhFn`, `Mathri.Asinh.atanh64F_faithful`). -/
def atanh_p0 : CertifiedAtanh where
  fn := atanh64Fn (Mathri.Log1p.lnAddPIR W) "mathri_atanh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.atanh_p0"
  sound := by
    rw [show (atanh64Fn (Mathri.Log1p.lnAddPIR W) "mathri_atanh_p0").run =
        atanh64F (Mathri.Log1p.lnAddP W) from
      funext (atanh64Fn_run (Mathri.Log1p.lnAddPIR_ok W) _)]
    exact atanh64F_faithful
      (Mathri.Log1p.lnAddP_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)

end Mathri.Asinh.F64.Inst
