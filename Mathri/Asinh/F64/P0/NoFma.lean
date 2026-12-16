/-
The FMA-free variants of the binary64 `asinh_p0`, `acosh_p0` and `atanh_p0`
(`Mathri.Asinh.F64.Inst`): `asinh_cr`'s FMA-free arguments and the FMA-free kernel of `log2_p0`
(`Mathri.Asinh.F64.P0.NoFma.Fn`), faithful with no axiom (`asinhPNF_faithful`,
`acoshPNF_faithful`, `atanhPNF_faithful`), on the kernel data of the binary64 `log2`.
-/
module

public import Mathri.Asinh.F64.P0.NoFma.Spec
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P0.NoFma

open Mathri.Asinh Mathri.Log2.F64.Data

/-- `mathri_asinh_p0` without FMA. -/
def asinh_p0NoFma : CertifiedAsinh where
  fn := asinhPNFn W "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.asinh_p0NoFma"
  sound := by
    rw [show (asinhPNFn W "mathri_asinh_p0").run = asinhPNF W from funext (asinhPNFn_run W _)]
    exact asinhPNF_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

/-- `mathri_acosh_p0` without FMA. -/
def acosh_p0NoFma : CertifiedAcosh where
  fn := acoshPNFn W "mathri_acosh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.acosh_p0NoFma"
  sound := by
    rw [show (acoshPNFn W "mathri_acosh_p0").run = acoshPNF W from funext (acoshPNFn_run W _)]
    exact acoshPNF_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

/-- `mathri_atanh_p0` without FMA. -/
def atanh_p0NoFma : CertifiedAtanh where
  fn := atanhPNFn W "mathri_atanh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.atanh_p0NoFma"
  sound := by
    rw [show (atanhPNFn W "mathri_atanh_p0").run = atanhPNF W from funext (atanhPNFn_run W _)]
    exact atanhPNF_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

end Mathri.Asinh.F64.P0.NoFma
