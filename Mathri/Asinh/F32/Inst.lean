/-
The binary32 `asinh`, `acosh` and `atanh` (`Mathri.Asinh.F32.Fn`) on the FMA-free kernel of the
binary64 `log2_p0` (`Mathri.Log2.F64.Data.W`): `mathri_<f>_p0`, faithful with no axiom, and
`mathri_<f>_cr`, correctly rounded under `Mathri.TMD.<f>_tmd`, with its hard cases as exceptions.
-/
import Mathri.Asinh.F32.Core
import Mathri.Asinh.F32.CR.TMD
import Mathri.Asinh.Promise
import Mathri.Log2.F64.Inst

namespace Mathri.Asinh.F32.Inst

open Mathri.Asinh Mathri.Exp2 Mathri.F64 Mathri.Log2 Mathri.Log2.F64.Data
open Mathri.Atan (HardOK ZeroOK exOf ofW sgnOr atExF nan32 wordOf)

set_option maxRecDepth 100000

theorem asinhf_hard : HardOK Mathri.TMD.asinhfHard = true := by decide +kernel
theorem acoshf_hard : HardOK Mathri.TMD.acoshfHard = true := by decide +kernel
theorem atanhf_hard : HardOK Mathri.TMD.atanhfHard = true := by decide +kernel

theorem asinhf_zero0 : ZeroOK (asinhfF W []) = true := by
  float_decide [ZeroOK, asinhfG, asinhKerF, lpF, l64Pre, l64nKer, ofW, sgnOr, atExF, extF, rndF,
    f64w, nan32, W]

theorem asinhf_zero : ZeroOK (asinhfF W (exOf Mathri.TMD.asinhfHard)) = true := by
  float_decide [ZeroOK, asinhfG, asinhKerF, lpF, l64Pre, l64nKer, ofW, sgnOr, atExF, exOf, extF,
    rndF, f64w, nan32, W, Mathri.TMD.asinhfHard]

theorem atanhf_zero0 : ZeroOK (atanhfF W []) = true := by
  float_decide [ZeroOK, atanhfG, atanhKerF, lpF, l64Pre, l64nKer, ofW, sgnOr, atExF, extF, rndF,
    f64w, nan32, W]

theorem atanhf_zero : ZeroOK (atanhfF W (exOf Mathri.TMD.atanhfHard)) = true := by
  float_decide [ZeroOK, atanhfG, atanhKerF, lpF, l64Pre, l64nKer, ofW, sgnOr, atExF, exOf, extF,
    rndF, f64w, nan32, W, Mathri.TMD.atanhfHard]

def asinhf_p0 : CertifiedAsinhf where
  fn := asinhfFn W [] "mathri_asinhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.Inst.asinhf_p0"
  sound := by
    rw [show (asinhfFn W [] "mathri_asinhf_p0").run = asinhfF W [] from
      funext (asinhfFn_run W [] _ _)]
    exact asinhfG_faithful (asinhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      asinhf_zero0

/-- The hash of the exceptions of `asinhf_cr` (`tools/exhash.py --list asinhfHard`). -/
def asinhfH : Mathri.IR.ExHash := ⟨0x767d8aa5#32, 8⟩

theorem asinhfH_ok : asinhfH.use (exOf Mathri.TMD.asinhfHard) = true := by decide +kernel

def asinhf_cr : CertifiedAsinhfCR where
  fn := asinhfFn W (exOf Mathri.TMD.asinhfHard) "mathri_asinhf_cr" asinhfH
  theorem_ := "Mathri.Asinh.F32.Inst.asinhf_cr"
  sound := by
    rw [show (asinhfFn W (exOf Mathri.TMD.asinhfHard) "mathri_asinhf_cr" asinhfH).run =
      asinhfF W (exOf Mathri.TMD.asinhfHard) from funext (asinhfFn_run W _ _ _)]
    exact asinhfG_cr (asinhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      asinhf_hard Mathri.TMD.asinhf_tmd asinhf_zero

def acoshf_p0 : CertifiedAcoshf where
  fn := acoshfFn W [] "mathri_acoshf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.Inst.acoshf_p0"
  sound := by
    rw [show (acoshfFn W [] "mathri_acoshf_p0").run = acoshfF W [] from
      funext (acoshfFn_run W [] _ _)]
    exact acoshfG_faithful (acoshKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)

/-- The hash of the exceptions of `acoshf_cr` (`tools/exhash.py --list acoshfHard`). -/
def acoshfH : Mathri.IR.ExHash := ⟨0x9120d259#32, 7⟩

theorem acoshfH_ok : acoshfH.use (exOf Mathri.TMD.acoshfHard) = true := by decide +kernel

def acoshf_cr : CertifiedAcoshfCR where
  fn := acoshfFn W (exOf Mathri.TMD.acoshfHard) "mathri_acoshf_cr" acoshfH
  theorem_ := "Mathri.Asinh.F32.Inst.acoshf_cr"
  sound := by
    rw [show (acoshfFn W (exOf Mathri.TMD.acoshfHard) "mathri_acoshf_cr" acoshfH).run =
      acoshfF W (exOf Mathri.TMD.acoshfHard) from funext (acoshfFn_run W _ _ _)]
    exact acoshfG_cr (acoshKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      acoshf_hard Mathri.TMD.acoshf_tmd

def atanhf_p0 : CertifiedAtanhf where
  fn := atanhfFn W [] "mathri_atanhf_p0"
  p := 0
  theorem_ := "Mathri.Asinh.F32.Inst.atanhf_p0"
  sound := by
    rw [show (atanhfFn W [] "mathri_atanhf_p0").run = atanhfF W [] from
      funext (atanhfFn_run W [] _ _)]
    exact atanhfG_faithful (atanhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      atanhf_zero0

def atanhf_cr : CertifiedAtanhfCR where
  fn := atanhfFn W (exOf Mathri.TMD.atanhfHard) "mathri_atanhf_cr"
  theorem_ := "Mathri.Asinh.F32.Inst.atanhf_cr"
  sound := by
    rw [show (atanhfFn W (exOf Mathri.TMD.atanhfHard) "mathri_atanhf_cr").run =
      atanhfF W (exOf Mathri.TMD.atanhfHard) from funext (atanhfFn_run W _ _ _)]
    exact atanhfG_cr (atanhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
      atanhf_hard Mathri.TMD.atanhf_tmd atanhf_zero

end Mathri.Asinh.F32.Inst
