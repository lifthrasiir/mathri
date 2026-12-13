/-
The binary64 `asinh`, `acosh` and `atanh` (`Mathri.Asinh.F64.Fn`, `AcoshFn`, `AtanhFn`):
`mathri_asinh_p0`, `mathri_acosh_p0` and `mathri_atanh_p0`, faithful with no axiom
(`asinh64F_faithful`, `acosh64F_faithful`, `atanh64F_faithful`), on the kernel data of the binary64
`log2` (`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`). The programs need FMA.
-/
module

public import Mathri.Asinh.F64.Spec
public import Mathri.Log2.F64.Inst
public import Mathri.Asinh.F64.AcoshSpec
public import Mathri.Asinh.F64.AtanhSpec

@[expose] public section

namespace Mathri.Asinh.F64.Inst

open Mathri.Asinh Mathri.Log2.F64.Data

/-- The faithful function. -/
def asinh_p0 : CertifiedAsinh where
  fn := asinh64Fn W "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.asinh_p0"
  sound := by
    rw [show (asinh64Fn W "mathri_asinh_p0").run = asinh64F W from funext (asinh64Fn_run W _)]
    exact asinh64F_faithful Mathri.Log2.F64.Inst.inst

/-- The faithful binary64 `acosh` (`Mathri.Asinh.F64.AcoshFn`, `Mathri.Asinh.acosh64F_faithful`). -/
def acosh_p0 : CertifiedAcosh where
  fn := acosh64Fn W "mathri_acosh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.acosh_p0"
  sound := by
    rw [show (acosh64Fn W "mathri_acosh_p0").run = acosh64F W from funext (acosh64Fn_run W _)]
    exact acosh64F_faithful Mathri.Log2.F64.Inst.inst

/-- The faithful binary64 `atanh` (`Mathri.Asinh.F64.AtanhFn`, `Mathri.Asinh.atanh64F_faithful`). -/
def atanh_p0 : CertifiedAtanh where
  fn := atanh64Fn W "mathri_atanh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.Inst.atanh_p0"
  sound := by
    rw [show (atanh64Fn W "mathri_atanh_p0").run = atanh64F W from funext (atanh64Fn_run W _)]
    exact atanh64F_faithful Mathri.Log2.F64.Inst.inst

end Mathri.Asinh.F64.Inst
