/-
The FMA-free variants of the binary64 `asinh_p0`, `acosh_p0` and `atanh_p0`, faithful with no axiom:

* `asinh_p0NoFma` and the others: `h + l` of the kernel of `Mathri.Asinh.F64.NoFma.Near`, with `x` itself
  for the tiny inputs of `asinh` and `atanh`;
* `asinh_base2NoFma` and the others, their programs off that kernel's domain, called cold: `asinh_cr`'s
  arguments on Dekker's products and the kernel of `log2_p0` (`Mathri.Asinh.F64.P0.NoFma.Fn`).
-/
module

public import Mathri.Asinh.F64.NoFma.Fn
public import Mathri.Asinh.F64.P0.NoFma.Spec
public import Mathri.Asinh.F64.Tiny
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P0.NoFma

open Mathri.Asinh Mathri.Log2.F64.Data

/-- `asinh` on `log2`'s kernel. -/
def asinh_base2NoFma : CertifiedAsinh where
  fn := asinhPNFn W "mathri_asinh_p0_base2"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.asinh_base2NoFma"
  sound := by
    rw [show (asinhPNFn W "mathri_asinh_p0_base2").run = asinhPNF W from funext (asinhPNFn_run W _)]
    exact asinhPNF_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

/-- `acosh` on `log2`'s kernel. -/
def acosh_base2NoFma : CertifiedAcosh where
  fn := acoshPNFn W "mathri_acosh_p0_base2"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.acosh_base2NoFma"
  sound := by
    rw [show (acoshPNFn W "mathri_acosh_p0_base2").run = acoshPNF W from funext (acoshPNFn_run W _)]
    exact acoshPNF_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

/-- `atanh` on `log2`'s kernel. -/
def atanh_base2NoFma : CertifiedAtanh where
  fn := atanhPNFn W "mathri_atanh_p0_base2"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.atanh_base2NoFma"
  sound := by
    rw [show (atanhPNFn W "mathri_atanh_p0_base2").run = atanhPNF W from funext (atanhPNFn_run W _)]
    exact atanhPNF_faithful Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst

/-! ## On the kernel of `Near` -/

/-- `mathri_asinh_p0` without FMA. -/
def asinh_p0NoFma : CertifiedAsinh where
  fn := tinyFn wT26 (asnP0Fn (coldFn asinh_base2NoFma.fn "asinh_p0_full_nf") "") "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.asinh_p0NoFma"
  sound := tiny26_asinh le_rfl (asnP0Fn_spec (coldFn_asinh asinh_base2NoFma.sound _) _) _

/-- `mathri_acosh_p0` without FMA. -/
def acosh_p0NoFma : CertifiedAcosh where
  fn := acnP0Fn (coldFn acosh_base2NoFma.fn "acosh_p0_full_nf") "mathri_acosh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.acosh_p0NoFma"
  sound := acnP0Fn_spec (coldFn_acosh acosh_base2NoFma.sound _) _

/-- `mathri_atanh_p0` without FMA. -/
def atanh_p0NoFma : CertifiedAtanh where
  fn := tinyFn wT26 (atnP0Fn (coldFn atanh_base2NoFma.fn "atanh_p0_full_nf") "") "mathri_atanh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.NoFma.atanh_p0NoFma"
  sound := tiny26_atanh le_rfl (atnP0Fn_spec (coldFn_atanh atanh_base2NoFma.sound _) _) _

end Mathri.Asinh.F64.P0.NoFma
