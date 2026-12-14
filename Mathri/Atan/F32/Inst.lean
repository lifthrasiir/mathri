/-
The binary32 `atan`, `asin` and `acos` (`Mathri.Atan.F32.Fn`) on the core of
`Mathri.Atan.F32.Data`: `mathri_<f>_p0`, faithful in every rounding mode with no axiom
(`Mathri.Atan.F32.AnyMode`), and `mathri_<f>_cr`, correctly rounded under `Mathri.TMD.<f>_tmd`,
with its hard cases as exceptions.

`mathri_asinf_p0` and `mathri_acosf_p0` are instead the programs of round-to-nearest on the
square-root reduction (`Mathri.Atan.F32.P0.Fn`, with FMA); the registry runs `asinf_p0w` and
`acosf_p0w` (`mathri_<f>_p0_any`) outside round-to-nearest, and `asinf_p0nf`, `acosf_p0nf` (the same
programs under the public name) without FMA.
-/
module

import Mathri.Atan.F32.Spec
public import Mathri.Atan.F32.AnyMode.Spec
public import Mathri.Atan.F32.P0.Fn
public import Mathri.Atan.F32.Data

@[expose] public section

namespace Mathri.Atan.F32.Inst

open Mathri.Atan Mathri.F64 Mathri.Atan.F32.Data
open Mathri.F32 (nan32 ofW sgnOr)

set_option maxRecDepth 100000

theorem atanf_hard : HardOK Mathri.TMD.atanfHard = true := by decide +kernel
theorem asinf_hard : HardOK Mathri.TMD.asinfHard = true := by decide +kernel
theorem acosf_hard : HardOK Mathri.TMD.acosfHard = true := by decide +kernel

theorem atanf_zero : ZeroOK (atanfF W (exOf Mathri.TMD.atanfHard)) = true := by
  float_decide [ZeroOK, atanfG, atanKerF, atKF, atTab, atPolyF, atRedF, ofW, sgnOr, atExF, exOf,
    extF, rndF, f64w, wSH, w64, wI64, wOne, wPI2, wPI2f, nan32, W, Mathri.TMD.atanfHard]

theorem asinf_zero : ZeroOK (asinfF W (exOf Mathri.TMD.asinfHard)) = true := by
  float_decide [ZeroOK, asinfG, asinKerF, atCoF, atKF, atTab, atPolyF, atRedF, ofW, sgnOr, atExF,
    exOf, extF, rndF, f64w, wSH, w64, wI64, wOne, wPI2, nan32, W, Mathri.TMD.asinfHard]

def atanf_p0 : CertifiedAtanf where
  fn := atanfFnW W "mathri_atanf_p0"
  p := 0
  theorem_ := "Mathri.Atan.F32.Inst.atanf_p0"
  sound := atanfFnW_faithful_rn inst _

theorem atanf_p0_any (m : Mathri.IR.Mode) : AtanSpec32 (atanf_p0.fn.runM m) 0 :=
  atanfFnW_faithful inst _ m

/-- The hash of the exceptions of `atanf_cr` (`tools/exhash.py --list atanfHard`). -/
def atanfH : Mathri.IR.ExHash := ⟨0x3f063c8d#32, 5⟩

private theorem atanfH_ok : atanfH.use (exOf Mathri.TMD.atanfHard) = true := by decide +kernel

def atanf_cr : CertifiedAtanfCR where
  fn := atanfFn W (exOf Mathri.TMD.atanfHard) "mathri_atanf_cr" atanfH
  theorem_ := "Mathri.Atan.F32.Inst.atanf_cr"
  sound := atanfFn_cr inst _ atanf_hard Mathri.TMD.atanf_tmd atanf_zero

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

def asinf_cr : CertifiedAsinfCR where
  fn := asinfFn W (exOf Mathri.TMD.asinfHard) "mathri_asinf_cr"
  theorem_ := "Mathri.Atan.F32.Inst.asinf_cr"
  sound := asinfFn_cr inst _ asinf_hard Mathri.TMD.asinf_tmd asinf_zero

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

/-- The hash of the exceptions of `acosf_cr` (`tools/exhash.py --list acosfHard`). -/
def acosfH : Mathri.IR.ExHash := ⟨0x5073621d#32, 4⟩

private theorem acosfH_ok : acosfH.use (exOf Mathri.TMD.acosfHard) = true := by decide +kernel

def acosf_cr : CertifiedAcosfCR where
  fn := acosfFn W (exOf Mathri.TMD.acosfHard) "mathri_acosf_cr" acosfH
  theorem_ := "Mathri.Atan.F32.Inst.acosf_cr"
  sound := acosfFn_cr inst _ acosf_hard Mathri.TMD.acosf_tmd

end Mathri.Atan.F32.Inst
