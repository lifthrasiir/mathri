/-
`mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in`: the fast paths of `Mathri.Asinh.F64.IN.Quick` in
front of the programs of `Mathri.Asinh.F64.IN.Inst`, which alone need the axioms `Mathri.TMD.asinh_in_tmd`,
`acosh_in_tmd` and `atanh_in_tmd`.
-/
module

public import Mathri.Asinh.F64.IN.Inst
public import Mathri.Asinh.F64.IN.Quick

@[expose] public section

namespace Mathri.Asinh.F64.IN.Gen

open Mathri.Asinh

def asinh_in : CertifiedAsinhIn where
  fn := asinhQInFn Inst.asinh_in.fn "asinh_in_full" "mathri_asinh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Gen.asinh_in"
  sound := asinhQInFn_spec Inst.asinh_in.sound _ _

def acosh_in : CertifiedAcoshIn where
  fn := acoshQInFn Inst.acosh_in.fn "acosh_in_full" "mathri_acosh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Gen.acosh_in"
  sound := acoshQInFn_spec Inst.acosh_in.sound _ _

def atanh_in : CertifiedAtanhIn where
  fn := atanhQInFn Inst.atanh_in.fn "atanh_in_full" "mathri_atanh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Gen.atanh_in"
  sound := atanhQInFn_spec Inst.atanh_in.sound _ _

end Mathri.Asinh.F64.IN.Gen
