/-
The FMA-free variants of the binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`
(`Mathri.Asinh.F64.P26.Inst`): each FMA a product and a sum (`Mathri.Asinh.F64.P26.NoFma.Fn`),
within `2^26` ulp with no axiom (`asinhP26NF_spec`, `acoshP26NF_spec`, `atanhP26NF_spec`), on the
data of `mathri_log_p1` (`Mathri.Log2.F64.P1.Data.PE`).
-/
module

public import Mathri.Asinh.F64.P26.NoFma.Spec
public import Mathri.Log2.F64.P1.Data

@[expose] public section

namespace Mathri.Asinh.F64.P26.NoFma

open Mathri.Asinh Mathri.Log2.F64.P1.Data

/-- `mathri_asinh_p26` without FMA. -/
def asinh_p26NoFma : CertifiedAsinh where
  fn := ⟨"mathri_asinh_p26", asinhP26NIR PE⟩
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.NoFma.asinh_p26NoFma"
  sound := by
    rw [show (⟨"mathri_asinh_p26", asinhP26NIR PE⟩ : Mathri.IR.Fn1D).run = asinhP26NF PE from
      funext (asinhP26NIR_eval PE)]
    exact asinhP26NF_spec instE

/-- `mathri_acosh_p26` without FMA. -/
def acosh_p26NoFma : CertifiedAcosh where
  fn := ⟨"mathri_acosh_p26", acoshP26NIR PE⟩
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.NoFma.acosh_p26NoFma"
  sound := by
    rw [show (⟨"mathri_acosh_p26", acoshP26NIR PE⟩ : Mathri.IR.Fn1D).run = acoshP26NF PE from
      funext (acoshP26NIR_eval PE)]
    exact acoshP26NF_spec instE

/-- `mathri_atanh_p26` without FMA. -/
def atanh_p26NoFma : CertifiedAtanh where
  fn := ⟨"mathri_atanh_p26", atanhP26NIR PE⟩
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.NoFma.atanh_p26NoFma"
  sound := by
    rw [show (⟨"mathri_atanh_p26", atanhP26NIR PE⟩ : Mathri.IR.Fn1D).run = atanhP26NF PE from
      funext (atanhP26NIR_eval PE)]
    exact atanhP26NF_spec instE

end Mathri.Asinh.F64.P26.NoFma
