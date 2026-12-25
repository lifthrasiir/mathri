/-
The binary64 `asinh` and `acosh` within `2^26` ulp (`Mathri.Asinh.F64.P26.Fn`): `mathri_asinh_p26` and
`mathri_acosh_p26`, with no axiom (`asinhP26F_spec`, `acoshP26F_spec`), on the data of `mathri_log_p1`
(`Mathri.Log2.F64.P1.Data.PE`). `mathri_atanh_p26` is in `Mathri.Asinh.F64.P26.Gen`. The programs need FMA.
-/
module

public import Mathri.Asinh.F64.P26.Spec
public import Mathri.Log2.F64.P1.Data

@[expose] public section

namespace Mathri.Asinh.F64.P26.Inst

open Mathri.Asinh Mathri.Log2.F64.P1.Data

/-- Within `2^26` ulp. -/
def asinh_p26 : CertifiedAsinh where
  fn := ⟨"mathri_asinh_p26", asinhP26IR PE⟩
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.Inst.asinh_p26"
  sound := by
    rw [show (⟨"mathri_asinh_p26", asinhP26IR PE⟩ : Mathri.IR.Fn1D).run = asinhP26F PE from
      funext (asinhP26IR_eval PE)]
    exact asinhP26F_spec instE

/-- Within `2^26` ulp. -/
def acosh_p26 : CertifiedAcosh where
  fn := ⟨"mathri_acosh_p26", acoshP26IR PE⟩
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.Inst.acosh_p26"
  sound := by
    rw [show (⟨"mathri_acosh_p26", acoshP26IR PE⟩ : Mathri.IR.Fn1D).run = acoshP26F PE from
      funext (acoshP26IR_eval PE)]
    exact acoshP26F_spec instE

end Mathri.Asinh.F64.P26.Inst
