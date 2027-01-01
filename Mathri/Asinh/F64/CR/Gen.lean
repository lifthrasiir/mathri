/-
`mathri_asinh_cr`, `mathri_acosh_cr` and `mathri_atanh_cr`, the correctly rounded binary64 functions: the
fast paths of `Mathri.Asinh.F64.CR.FastXFn`, `AcoshAll` and `AtanhHalfFn`, each in front of the program
without one (`Mathri.Asinh.F64.CR.Inst`, kept as the work versions `mathri_<f>_cr_base2`), under the axiom
of its accurate path. In front of `asinh` and `atanh`, `x` itself for a tiny `x`
(`Mathri.Asinh.tinyCrFn`). `mathri_atanh_cr_ln`, a work version, is `atanh` on `log`'s own kernel
(`AtanhFastXFn`). The FMA-free variants are those programs'.
-/
module

public import Mathri.Asinh.F64.CR.AcoshAll
public import Mathri.Asinh.F64.CR.AtanhHalfFn
public import Mathri.Asinh.F64.CR.FastXFn
public import Mathri.Asinh.F64.CR.Inst
public import Mathri.Asinh.F64.CR.TinyFn

@[expose] public section

namespace Mathri.Asinh.F64.CR.Gen

open Mathri.Asinh

/-- The correctly rounded `asinh`. -/
def asinh_cr : CertifiedAsinhCR where
  fn := tinyCrFn wT26 (asinhFastFn Inst.asinh_cr.fn "asinh_slow" "") "mathri_asinh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Gen.asinh_cr"
  sound := tinyCrFn_asinh (asinhFastFn_spec Inst.asinh_cr.sound _ _) _

/-- The correctly rounded `acosh`. -/
def acosh_cr : CertifiedAcoshCR where
  fn := acoshFastFn Inst.acosh_cr.fn "acosh_slow" "mathri_acosh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Gen.acosh_cr"
  sound := acoshFastFn_spec Inst.acosh_cr.sound _ _

/-- The correctly rounded `atanh`. -/
def atanh_cr : CertifiedAtanhCR where
  fn := tinyCrFn wT27 (atanhHalfFn Inst.atanh_cr.fn "atanh_slow" "") "mathri_atanh_cr"
  theorem_ := "Mathri.Asinh.F64.CR.Gen.atanh_cr"
  sound := tinyCrFn_atanh (atanhHalfFn_spec Inst.atanh_cr.sound _ _) _

/-- `atanh` with the fast path in base `e`. -/
def atanh_ln : CertifiedAtanhCR where
  fn := atanhFastFn Inst.atanh_cr.fn "atanh_slow" "mathri_atanh_cr_ln"
  theorem_ := "Mathri.Asinh.F64.CR.Gen.atanh_ln"
  sound := atanhFastFn_spec Inst.atanh_cr.sound _ _

/-- `asinh` without the fast path. -/
def asinh_base2 : CertifiedAsinhCR where
  fn := { Inst.asinh_cr.fn with name := "mathri_asinh_cr_base2" }
  theorem_ := "Mathri.Asinh.F64.CR.Gen.asinh_base2"
  sound := Inst.asinh_cr.sound

/-- `acosh` without the fast path. -/
def acosh_base2 : CertifiedAcoshCR where
  fn := { Inst.acosh_cr.fn with name := "mathri_acosh_cr_base2" }
  theorem_ := "Mathri.Asinh.F64.CR.Gen.acosh_base2"
  sound := Inst.acosh_cr.sound

/-- `atanh` without the fast path. -/
def atanh_base2 : CertifiedAtanhCR where
  fn := { Inst.atanh_cr.fn with name := "mathri_atanh_cr_base2" }
  theorem_ := "Mathri.Asinh.F64.CR.Gen.atanh_base2"
  sound := Inst.atanh_cr.sound

end Mathri.Asinh.F64.CR.Gen
