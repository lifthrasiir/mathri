/-
The binary64 `cosh` (`Mathri.Sinh.F64.Fn`) and `sinh` (`Mathri.Sinh.F64.SinhFn`) on the binary64
`exp`'s kernel (`Mathri.Exp.F64.Inst.E`): `mathri_cosh_p0` and `mathri_sinh_p0`, faithful with no
axiom. The programs need FMA. `mathri_tanh_p0` is `Mathri.Sinh.F64.P0.GenTanh`.
-/
module

public import Mathri.Sinh.F64.Spec
public import Mathri.Sinh.F64.SinhSpec
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Sinh.F64.Inst

open Mathri.Sinh

/-- The faithful function. -/
def cosh_p0 : CertifiedCosh where
  fn := coshFn64 Mathri.Exp.F64.Inst.E "mathri_cosh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.Inst.cosh_p0"
  sound := coshFn64_spec Mathri.Exp.F64.Inst.inst _

/-- The faithful `sinh`. -/
def sinh_p0 : CertifiedSinh where
  fn := sinhFn64 Mathri.Exp.F64.Inst.E "mathri_sinh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.Inst.sinh_p0"
  sound := sinhFn64_spec Mathri.Exp.F64.Inst.inst _

end Mathri.Sinh.F64.Inst
