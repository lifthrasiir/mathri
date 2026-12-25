/-
`mathri_asinh_p0`, `mathri_acosh_p0` and `mathri_atanh_p0`: the faithful binary64 functions on the kernels
of the fast paths of the correctly rounded ones (`Mathri.Asinh.F64.P0.Fn`), with `x` itself for the
tiny inputs of `asinh` and `atanh` and the programs of `Mathri.Asinh.F64.Inst` as slow paths. No axiom.
-/
module

public import Mathri.Asinh.F64.Inst
public import Mathri.Asinh.F64.P0.Fn

@[expose] public section

namespace Mathri.Asinh.F64.P0.Gen

open Mathri.Asinh

def asinh_p0 : CertifiedAsinh where
  fn := asinhTinyNearFn (coldFn Inst.asinh_p0.fn "asinh_p0_full") "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.Gen.asinh_p0"
  sound := asinhTinyNearFn_spec (coldFn_asinh Inst.asinh_p0.sound _) _

def acosh_p0 : CertifiedAcosh where
  fn := acoshNearFn (coldFn Inst.acosh_p0.fn "acosh_p0_full") "mathri_acosh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.Gen.acosh_p0"
  sound := acoshNearFn_spec (coldFn_acosh Inst.acosh_p0.sound _) _

def atanh_p0 : CertifiedAtanh where
  fn := tinyFn wT26 (atanhNearFn (coldFn Inst.atanh_p0.fn "atanh_p0_full") "") "mathri_atanh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.Gen.atanh_p0"
  sound := tiny26_atanh le_rfl (atanhNearFn_spec (coldFn_atanh Inst.atanh_p0.sound _) _) _

end Mathri.Asinh.F64.P0.Gen
