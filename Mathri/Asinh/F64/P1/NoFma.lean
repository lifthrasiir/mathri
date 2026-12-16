/-
The FMA-free variants of the binary64 `asinh_p1`, `acosh_p1` and `atanh_p1`
(`Mathri.Asinh.F64.P1.Inst`): each FMA a product and a sum (`Mathri.Asinh.F64.P1.NoFma.Fn`),
within 2 ulp with no axiom (`asinhP1NF_spec`, `acoshP1NF_spec`, `atanhP1NF_spec`), on the
data of `mathri_log_p1` (`Mathri.Log2.F64.P1.Data.PE`).
-/
module

public import Mathri.Asinh.F64.P1.NoFma.Spec
public import Mathri.Log2.F64.P1.Data

@[expose] public section

namespace Mathri.Asinh.F64.P1.NoFma

open Mathri.Asinh Mathri.Log2.F64.P1.Data

/-- `mathri_asinh_p1` without FMA. -/
def asinh_p1NoFma : CertifiedAsinh where
  fn := ⟨"mathri_asinh_p1", asinhP1NIR PE⟩
  p := 1
  theorem_ := "Mathri.Asinh.F64.P1.NoFma.asinh_p1NoFma"
  sound := by
    rw [show (⟨"mathri_asinh_p1", asinhP1NIR PE⟩ : Mathri.IR.Fn1D).run = asinhP1NF PE from
      funext (asinhP1NIR_eval PE)]
    exact asinhP1NF_spec instE

/-- `mathri_acosh_p1` without FMA. -/
def acosh_p1NoFma : CertifiedAcosh where
  fn := ⟨"mathri_acosh_p1", acoshP1NIR PE⟩
  p := 1
  theorem_ := "Mathri.Asinh.F64.P1.NoFma.acosh_p1NoFma"
  sound := by
    rw [show (⟨"mathri_acosh_p1", acoshP1NIR PE⟩ : Mathri.IR.Fn1D).run = acoshP1NF PE from
      funext (acoshP1NIR_eval PE)]
    exact acoshP1NF_spec instE

/-- `mathri_atanh_p1` without FMA. -/
def atanh_p1NoFma : CertifiedAtanh where
  fn := ⟨"mathri_atanh_p1", atanhP1NIR PE⟩
  p := 1
  theorem_ := "Mathri.Asinh.F64.P1.NoFma.atanh_p1NoFma"
  sound := by
    rw [show (⟨"mathri_atanh_p1", atanhP1NIR PE⟩ : Mathri.IR.Fn1D).run = atanhP1NF PE from
      funext (atanhP1NIR_eval PE)]
    exact atanhP1NF_spec instE

end Mathri.Asinh.F64.P1.NoFma
