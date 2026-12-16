/-
The binary64 `asinh`, `acosh` and `atanh` within 2 ulp (`Mathri.Asinh.F64.P1.Fn`):
`mathri_asinh_p1`, `mathri_acosh_p1` and `mathri_atanh_p1`, with no axiom (`asinhP1F_spec`,
`acoshP1F_spec`, `atanhP1F_spec`), on the data of `mathri_log_p1` (`Mathri.Log2.F64.P1.Data.PE`).
The programs need FMA.
-/
module

public import Mathri.Asinh.F64.P1.Spec
public import Mathri.Log2.F64.P1.Data

@[expose] public section

namespace Mathri.Asinh.F64.P1.Inst

open Mathri.Asinh Mathri.Log2.F64.P1.Data

/-- Within 2 ulp. -/
def asinh_p1 : CertifiedAsinh where
  fn := ⟨"mathri_asinh_p1", asinhP1IR PE⟩
  p := 1
  theorem_ := "Mathri.Asinh.F64.P1.Inst.asinh_p1"
  sound := by
    rw [show (⟨"mathri_asinh_p1", asinhP1IR PE⟩ : Mathri.IR.Fn1D).run = asinhP1F PE from
      funext (asinhP1IR_eval PE)]
    exact asinhP1F_spec instE

/-- Within 2 ulp. -/
def acosh_p1 : CertifiedAcosh where
  fn := ⟨"mathri_acosh_p1", acoshP1IR PE⟩
  p := 1
  theorem_ := "Mathri.Asinh.F64.P1.Inst.acosh_p1"
  sound := by
    rw [show (⟨"mathri_acosh_p1", acoshP1IR PE⟩ : Mathri.IR.Fn1D).run = acoshP1F PE from
      funext (acoshP1IR_eval PE)]
    exact acoshP1F_spec instE

/-- Within 2 ulp. -/
def atanh_p1 : CertifiedAtanh where
  fn := ⟨"mathri_atanh_p1", atanhP1IR PE⟩
  p := 1
  theorem_ := "Mathri.Asinh.F64.P1.Inst.atanh_p1"
  sound := by
    rw [show (⟨"mathri_atanh_p1", atanhP1IR PE⟩ : Mathri.IR.Fn1D).run = atanhP1F PE from
      funext (atanhP1IR_eval PE)]
    exact atanhP1F_spec instE

end Mathri.Asinh.F64.P1.Inst
