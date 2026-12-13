/-
The binary32 `asinh`, `acosh` and `atanh` (`Mathri.Asinh.F32.Fn`) on the FMA-free kernel of the
binary64 `log2_p0` (`Mathri.Log2.F64.Data.W`): `mathri_<f>_p0`, faithful in every rounding mode
with no axiom (`Mathri.Asinh.F32.AnyMode`: the last rounding on the words, and `x` itself below
`2^-12` for `asinhf` and `atanhf`), and `mathri_<f>_cr`, correctly rounded under
`Mathri.TMD.<f>_tmd`, with its hard cases as exceptions.
-/
module

public import Mathri.Asinh.F32.Core
public import Mathri.Asinh.F32.AnyMode.Spec
public import Mathri.Asinh.F32.CR.TMD
public import Mathri.Asinh.Promise
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F32.Inst

open Mathri.Asinh Mathri.Exp2 Mathri.F64 Mathri.Log2 Mathri.Log2.F64.Data
open Mathri.F32 (nan32 ofW sgnOr)
open Mathri.Atan (HardOK ZeroOK exOf atExF)

set_option maxRecDepth 100000

theorem asinhf_hard : HardOK Mathri.TMD.asinhfHard = true := by decide +kernel
theorem acoshf_hard : HardOK Mathri.TMD.acoshfHard = true := by decide +kernel
theorem atanhf_hard : HardOK Mathri.TMD.atanhfHard = true := by decide +kernel

theorem asinhf_zero : ZeroOK (asinhfF W (exOf Mathri.TMD.asinhfHard)) = true := by
  float_decide [ZeroOK, asinhfG, asinhKerF, lpF, l64Pre, l64nKer, ofW, sgnOr, atExF, exOf, extF,
    rndF, f64w, nan32, W, Mathri.TMD.asinhfHard]

theorem atanhf_zero : ZeroOK (atanhfF W (exOf Mathri.TMD.atanhfHard)) = true := by
  float_decide [ZeroOK, atanhfG, atanhKerF, lpF, l64Pre, l64nKer, ofW, sgnOr, atExF, exOf, extF,
    rndF, f64w, nan32, W, Mathri.TMD.atanhfHard]

def asinhf_p0 : CertifiedAsinhf where
  fn := asinhfFnW W "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.Inst.asinhf_p0"
  sound := asinhfFnW_rn Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- **`mathri_asinhf_p0` in every rounding mode.** -/
theorem asinhf_p0_any (m : Mathri.IR.Mode) : AsinhSpec32 (asinhf_p0.fn.runM m) 0 :=
  asinhfFnW_any Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _ m

/-- The hash of the exceptions of `asinhf_cr` (`tools/exhash.py --list asinhfHard`). -/
def asinhfH : Mathri.IR.ExHash := ⟨0x767d8aa5#32, 8⟩

private theorem asinhfH_ok : asinhfH.use (exOf Mathri.TMD.asinhfHard) = true := by decide +kernel

def asinhf_cr : CertifiedAsinhfCR where
  fn := asinhfFn W (exOf Mathri.TMD.asinhfHard) "mathri_asinhf_cr" asinhfH
  theorem_ := "Mathri.Asinh.F32.Inst.asinhf_cr"
  sound := by
    rw [show (asinhfFn W (exOf Mathri.TMD.asinhfHard) "mathri_asinhf_cr" asinhfH).run =
      asinhfF W (exOf Mathri.TMD.asinhfHard) from funext (asinhfFn_run W _ _ _)]
    exact asinhfG_cr (asinhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      asinhf_hard Mathri.TMD.asinhf_tmd asinhf_zero

def acoshf_p0 : CertifiedAcoshf where
  fn := acoshfFnW W "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.Inst.acoshf_p0"
  sound := acoshfFnW_rn Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- **`mathri_acoshf_p0` in every rounding mode.** -/
theorem acoshf_p0_any (m : Mathri.IR.Mode) : AcoshSpec32 (acoshf_p0.fn.runM m) 0 :=
  acoshfFnW_any Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _ m

/-- The hash of the exceptions of `acoshf_cr` (`tools/exhash.py --list acoshfHard`). -/
def acoshfH : Mathri.IR.ExHash := ⟨0x9120d259#32, 7⟩

private theorem acoshfH_ok : acoshfH.use (exOf Mathri.TMD.acoshfHard) = true := by decide +kernel

def acoshf_cr : CertifiedAcoshfCR where
  fn := acoshfFn W (exOf Mathri.TMD.acoshfHard) "mathri_acoshf_cr" acoshfH
  theorem_ := "Mathri.Asinh.F32.Inst.acoshf_cr"
  sound := by
    rw [show (acoshfFn W (exOf Mathri.TMD.acoshfHard) "mathri_acoshf_cr" acoshfH).run =
      acoshfF W (exOf Mathri.TMD.acoshfHard) from funext (acoshfFn_run W _ _ _)]
    exact acoshfG_cr (acoshKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      acoshf_hard Mathri.TMD.acoshf_tmd

def atanhf_p0 : CertifiedAtanhf where
  fn := atanhfFnW W "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.Inst.atanhf_p0"
  sound := atanhfFnW_rn Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _

/-- **`mathri_atanhf_p0` in every rounding mode.** -/
theorem atanhf_p0_any (m : Mathri.IR.Mode) : AtanhSpec32 (atanhf_p0.fn.runM m) 0 :=
  atanhfFnW_any Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst _ m

def atanhf_cr : CertifiedAtanhfCR where
  fn := atanhfFn W (exOf Mathri.TMD.atanhfHard) "mathri_atanhf_cr"
  theorem_ := "Mathri.Asinh.F32.Inst.atanhf_cr"
  sound := by
    rw [show (atanhfFn W (exOf Mathri.TMD.atanhfHard) "mathri_atanhf_cr").run =
      atanhfF W (exOf Mathri.TMD.atanhfHard) from funext (atanhfFn_run W _ _ _)]
    exact atanhfG_cr (atanhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      atanhf_hard Mathri.TMD.atanhf_tmd atanhf_zero

end Mathri.Asinh.F32.Inst
