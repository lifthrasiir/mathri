/-
The `p0` programs of the binary32 `asin` and `acos` (`Mathri.Atan.F32.Fn`) on the core of
`Mathri.Atan.F32.Data`. The `p0` program of `atanf` is in `Mathri.Atan.F32.P0.Inst`; the `_cr`
programs are in `Mathri.Atan.F32.CR.CellPoly`.

`mathri_asinf_p0` and `mathri_acosf_p0` are the programs of round-to-nearest on the square-root
reduction (`Mathri.Atan.F32.P0.Fn`, with FMA); the registry runs `asinf_p0w` and `acosf_p0w`
(`mathri_<f>_p0_any`, faithful in every rounding mode with no axiom, `Mathri.Atan.F32.AnyMode`)
outside round-to-nearest, and `asinf_p0nf`, `acosf_p0nf` (the same programs under the public name)
without FMA.
-/
module

public import Mathri.Atan.F32.Spec
public import Mathri.Atan.F32.AnyMode.Spec
public import Mathri.Atan.F32.P0.Fn
public import Mathri.Atan.F32.Data

@[expose] public section

namespace Mathri.Atan.F32.Inst

open Mathri.Atan Mathri.F64 Mathri.Atan.F32.Data
open Mathri.F32 (nan32 ofW sgnOr)

set_option maxRecDepth 100000

def asinf_p0 : CertifiedAsinf where
  fn := asinfFnR "mathri_asinf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.asinf_p0"
  sound := asinfFnR_faithful _

/-- What `mathri_asinf_p0` runs outside round-to-nearest. -/
def asinf_p0w : CertifiedAsinf where
  fn := asinfFnW W "mathri_asinf_p0_any"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.asinf_p0w"
  sound := asinfFnW_faithful_rn inst _

theorem asinf_p0w_any (m : Mathri.IR.Mode) : AsinSpec32 (asinf_p0w.fn.runM m) 0 :=
  asinfFnW_faithful inst _ m

/-- `mathri_asinf_p0` without FMA: the program of `asinf_p0w`. -/
def asinf_p0nf : CertifiedAsinf where
  fn := asinfFnW W "mathri_asinf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.asinf_p0nf"
  sound := asinfFnW_faithful_rn inst _

theorem asinf_p0nf_any (m : Mathri.IR.Mode) : AsinSpec32 (asinf_p0nf.fn.runM m) 0 :=
  asinfFnW_faithful inst _ m

def acosf_p0 : CertifiedAcosf where
  fn := acosfFnR "mathri_acosf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.acosf_p0"
  sound := acosfFnR_faithful _

/-- What `mathri_acosf_p0` runs outside round-to-nearest. -/
def acosf_p0w : CertifiedAcosf where
  fn := acosfFnW W "mathri_acosf_p0_any"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.acosf_p0w"
  sound := acosfFnW_faithful_rn inst _

theorem acosf_p0w_any (m : Mathri.IR.Mode) : AcosSpec32 (acosf_p0w.fn.runM m) 0 :=
  acosfFnW_faithful inst _ m

/-- `mathri_acosf_p0` without FMA: the program of `acosf_p0w`. -/
def acosf_p0nf : CertifiedAcosf where
  fn := acosfFnW W "mathri_acosf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.acosf_p0nf"
  sound := acosfFnW_faithful_rn inst _

theorem acosf_p0nf_any (m : Mathri.IR.Mode) : AcosSpec32 (acosf_p0nf.fn.runM m) 0 :=
  acosfFnW_faithful inst _ m

end Mathri.Atan.F32.Inst
