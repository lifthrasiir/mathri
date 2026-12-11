/-
The binary32 `sinh`, `cosh` and `tanh` (`Mathri.Sinh.F32.Fn`) on the binary32 `exp`'s kernel
(`Mathri.Exp.F32.Inst.E`): `mathri_<f>_p0`, faithful with no axiom, and `mathri_<f>_cr`, correctly
rounded under `Mathri.TMD.<f>_tmd`, with its hard cases as exceptions. `S3 … S9` are the binary64
values nearest to `1/3!, 1/5!, 1/7!, 1/9!`.
-/
import Mathri.Sinh.F32.Spec
import Mathri.Exp.F32.Inst

namespace Mathri.Sinh.F32.Inst

open Mathri.Sinh Mathri.Exp Mathri.Exp2 Mathri.F64
open Mathri.Atan (HardOK ZeroOK exOf ofW sgnOr atExF nan32 wordOf)

set_option maxRecDepth 100000

def S : ShWords where
  E := Mathri.Exp.F32.Inst.E
  wS3 := 0x3fc5555555555555
  wS5 := 0x3f81111111111111
  wS7 := 0x3f2a01a01a01a01a
  wS9 := 0x3ec71de3a556c734

theorem inst : ShInst S (6243314768165359 / 9007199254740992 : ℚ)
    (8655072057804175 / 36028797018963968 : ℚ) (124984141550211 / 2251799813685248 : ℚ)
    (5544473941134967 / 576460752303423488 : ℚ) (6149018367977265 / 4611686018427387904 : ℚ)
    387270501 (47841608693713 / 75557863725914323419136 : ℚ)
    (6004799503160661 / 36028797018963968 : ℚ) (4803839602528529 / 576460752303423488 : ℚ)
    (3660068268593165 / 18446744073709551616 : ℚ) (1626697008263629 / 590295810358705651712 : ℚ)
    where
  exp := Mathri.Exp.F32.Inst.inst
  poly :=
    { dec := by decide +kernel
      bnd := by norm_num [abs_le] }

theorem sinhf_hard : HardOK Mathri.TMD.sinhfHard = true := by decide +kernel
theorem coshf_hard : HardOK Mathri.TMD.coshfHard = true := by decide +kernel
theorem tanhf_hard : HardOK Mathri.TMD.tanhfHard = true := by decide +kernel

theorem sinhf_zero0 : ZeroOK (sinhfF S []) = true := by
  float_decide [ZeroOK, sinhfG, sinhKerF, shPolyF, ofW, sgnOr, atExF, extF, rndF, f64w, nan32, S]

theorem sinhf_zero : ZeroOK (sinhfF S (exOf Mathri.TMD.sinhfHard)) = true := by
  float_decide [ZeroOK, sinhfG, sinhKerF, shPolyF, ofW, sgnOr, atExF, exOf, extF, rndF, f64w,
    nan32, S, Mathri.TMD.sinhfHard]

theorem tanhf_zero0 : ZeroOK (tanhfF S []) = true := by
  float_decide [ZeroOK, tanhfG, tanhKerF, sinhKerF, coshKerF, shEP, shEN, w32, shPolyF, efKerF,
    e2CoreF, e2PolyF, e2TabF, e2ScaleF, wSH, wBias, wHalf, ofW, sgnOr, atExF, extF, rndF, f64w,
    nan32, S, Mathri.Exp.F32.Inst.E, Mathri.Exp2.F32.Inst.W]

theorem tanhf_zero : ZeroOK (tanhfF S (exOf Mathri.TMD.tanhfHard)) = true := by
  float_decide [ZeroOK, tanhfG, tanhKerF, sinhKerF, coshKerF, shEP, shEN, w32, shPolyF, efKerF,
    e2CoreF, e2PolyF, e2TabF, e2ScaleF, wSH, wBias, wHalf, ofW, sgnOr, atExF, exOf, extF, rndF,
    f64w, nan32, S, Mathri.Exp.F32.Inst.E, Mathri.Exp2.F32.Inst.W, Mathri.TMD.tanhfHard]

def sinhf_p0 : CertifiedSinhf where
  fn := sinhfFn S [] "mathri_sinhf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.sinhf_p0"
  sound := sinhfFn_faithful inst _ sinhf_zero0

/-- The hash of the exceptions of `sinhf_cr` (`tools/exhash.py --list sinhfHard`). -/
def sinhfH : Mathri.IR.ExHash := ⟨0x6a661d0d#32, 4⟩

theorem sinhfH_ok : sinhfH.use (exOf Mathri.TMD.sinhfHard) = true := by decide +kernel

def sinhf_cr : CertifiedSinhfCR where
  fn := sinhfFn S (exOf Mathri.TMD.sinhfHard) "mathri_sinhf_cr" sinhfH
  theorem_ := "Mathri.Sinh.F32.Inst.sinhf_cr"
  sound := sinhfFn_cr inst _ sinhf_hard Mathri.TMD.sinhf_tmd sinhf_zero

def coshf_p0 : CertifiedCoshf where
  fn := coshfFn S [] "mathri_coshf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.coshf_p0"
  sound := coshfFn_faithful inst.exp _

def coshf_cr : CertifiedCoshfCR where
  fn := coshfFn S (exOf Mathri.TMD.coshfHard) "mathri_coshf_cr"
  theorem_ := "Mathri.Sinh.F32.Inst.coshf_cr"
  sound := coshfFn_cr inst.exp _ coshf_hard Mathri.TMD.coshf_tmd

def tanhf_p0 : CertifiedTanhf where
  fn := tanhfFn S [] "mathri_tanhf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.tanhf_p0"
  sound := tanhfFn_faithful inst _ tanhf_zero0

/-- The hash of the exceptions of `tanhf_cr` (`tools/exhash.py --list tanhfHard`). -/
def tanhfH : Mathri.IR.ExHash := ⟨0xa4fd5d0d#32, 4⟩

theorem tanhfH_ok : tanhfH.use (exOf Mathri.TMD.tanhfHard) = true := by decide +kernel

def tanhf_cr : CertifiedTanhfCR where
  fn := tanhfFn S (exOf Mathri.TMD.tanhfHard) "mathri_tanhf_cr" tanhfH
  theorem_ := "Mathri.Sinh.F32.Inst.tanhf_cr"
  sound := tanhfFn_cr inst _ tanhf_hard Mathri.TMD.tanhf_tmd tanhf_zero

end Mathri.Sinh.F32.Inst
