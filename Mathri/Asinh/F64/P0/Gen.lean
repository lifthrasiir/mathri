/-
`mathri_asinh_p0`, `mathri_acosh_p0` and `mathri_atanh_p0`: the faithful binary64 functions on the kernels
of the fast paths of the correctly rounded ones (`Mathri.Asinh.F64.P0.Fn`), with the programs of
`Mathri.Asinh.F64.Inst` as slow paths. No axiom.
-/
module

public import Mathri.Asinh.F64.Inst
public import Mathri.Asinh.F64.P0.Fn

@[expose] public section

namespace Mathri.Asinh.F64.P0.Gen

open Mathri.Asinh

def asinh_p0 : CertifiedAsinh where
  fn := asinhNearFn Inst.asinh_p0.fn "asinh_p0_full" "mathri_asinh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.Gen.asinh_p0"
  sound := asinhNearFn_spec Inst.asinh_p0.sound _ _

def acosh_p0 : CertifiedAcosh where
  fn := acoshNearFn Inst.acosh_p0.fn "acosh_p0_full" "mathri_acosh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.Gen.acosh_p0"
  sound := acoshNearFn_spec Inst.acosh_p0.sound _ _

def atanh_p0 : CertifiedAtanh where
  fn := atanhNearFn Inst.atanh_p0.fn "atanh_p0_full" "mathri_atanh_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F64.P0.Gen.atanh_p0"
  sound := atanhNearFn_spec Inst.atanh_p0.sound _ _

end Mathri.Asinh.F64.P0.Gen
