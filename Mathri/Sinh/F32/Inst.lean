/-
The binary32 `sinh`, `cosh` and `tanh` (`Mathri.Sinh.F32.Fn`) on the binary32 `exp`'s kernel
(`Mathri.Exp.F32.Inst.E`): `mathri_<f>_p0`, faithful with no axiom, and `mathri_<f>_cr`, correctly
rounded under `Mathri.TMD.<f>_tmd`, with its hard cases as exceptions. `mathri_tanhf_p0`,
`mathri_sinhf_p0_any` and `mathri_coshf_p0_any` round last on the words and are faithful in every
rounding mode (`Mathri.Sinh.F32.AnyMode.Spec`, `Mathri.Sinh.F32.AnyMode.Tanh`); `mathri_sinhf_p0`
and `mathri_coshf_p0` are the same kernels rounded by the hardware, faithful in round-to-nearest,
which run the former in the other modes. `S3 … S9` are the binary64
values nearest to `1/3!, 1/5!, 1/7!, 1/9!`.
-/
module

public import Mathri.Sinh.F32.Spec
public import Mathri.Exp.F32.Inst
public import Mathri.Sinh.F32.AnyMode.Tanh

@[expose] public section

namespace Mathri.Sinh.F32.Inst

open FloatLib.Floats Mathri.Sinh Mathri.Exp Mathri.Exp2 Mathri.F64
open Mathri.F32 (nan32 ofW sgnOr)
open Mathri.Atan (HardOK ZeroOK exOf atExF)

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

theorem sinhf_zero : ZeroOK (sinhfF S (exOf Mathri.TMD.sinhfHard)) = true := by
  float_decide [ZeroOK, sinhfG, sinhKerF, shPolyF, ofW, sgnOr, atExF, exOf, extF, rndF, f64w,
    nan32, S, Mathri.TMD.sinhfHard]

theorem tanhf_zero : ZeroOK (tanhfF S (exOf Mathri.TMD.tanhfHard)) = true := by
  float_decide [ZeroOK, tanhfG, tanhKerF, sinhKerF, coshKerF, shEP, shEN, w32, shPolyF, efKerF,
    e2CoreF, e2PolyF, e2TabF, e2ScaleF, wSH, wBias, wHalf, ofW, sgnOr, atExF, exOf, extF, rndF,
    f64w, nan32, S, Mathri.Exp.F32.Inst.E, Mathri.Exp2.F32.Inst.W, Mathri.TMD.tanhfHard]

/-- The kernel at `ax = 0` rounds to `+0` in every mode. -/
theorem sinhf_zeroW (m : Mathri.IR.Mode) :
    Mathri.F32.rndWF (sinhKerM m S 0#32) = ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> float_decide [sinhKerM, shPolyM, S]

/-- The kernel at `ax = 0` rounds to `+0` in round-to-nearest. -/
theorem sinhf_zeroR : F64.rndF (sinhKerM .nearest S 0#32) = ExecFloat.Binary.ofNatBits 0 := by
  float_decide [sinhKerM, shPolyM, S, F64.rndF]

/-- The faithful function, in round-to-nearest: the kernel rounded by the hardware. Outside
round-to-nearest the C runs `sinhf_p0w` (`Mathri.Registry.altModes32`). -/
def sinhf_p0 : CertifiedSinhf where
  fn := sinhfFnR S "mathri_sinhf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.sinhf_p0"
  sound := sinhfFnR_faithful inst Mathri.Exp.F32.Inst.poly63 _ sinhf_zeroR

/-- The faithful function, in every rounding mode: the kernel rounded on the words. -/
def sinhf_p0w : CertifiedSinhf where
  fn := sinhfFnW S "mathri_sinhf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.sinhf_p0w"
  sound := sinhfFnW_faithful_rn inst Mathri.Exp.F32.Inst.poly63 _ (sinhf_zeroW _)

/-- `sinhf_p0w` is faithful in every rounding mode. -/
theorem sinhf_p0w_any (m : Mathri.IR.Mode) : SinhSpec32 (sinhf_p0w.fn.runM m) 0 :=
  sinhfFnW_faithful inst Mathri.Exp.F32.Inst.poly63 _ m (sinhf_zeroW m)

/-- The hash of the exceptions of `sinhf_cr` (`tools/exhash.py --list sinhfHard`). -/
def sinhfH : Mathri.IR.ExHash := ⟨0x6a661d0d#32, 4⟩

private theorem sinhfH_ok : sinhfH.use (exOf Mathri.TMD.sinhfHard) = true := by decide +kernel

def sinhf_cr : CertifiedSinhfCR where
  fn := sinhfFn S (exOf Mathri.TMD.sinhfHard) "mathri_sinhf_cr" sinhfH
  theorem_ := "Mathri.Sinh.F32.Inst.sinhf_cr"
  sound := sinhfFn_cr inst _ sinhf_hard Mathri.TMD.sinhf_tmd sinhf_zero

/-- The faithful function, in round-to-nearest: the kernel rounded by the hardware. Outside
round-to-nearest the C runs `coshf_p0w` (`Mathri.Registry.altModes32`). -/
def coshf_p0 : CertifiedCoshf where
  fn := coshfFnR S "mathri_coshf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.coshf_p0"
  sound := coshfFnR_faithful inst.exp Mathri.Exp.F32.Inst.poly63 _

/-- The faithful function, in every rounding mode: the kernel rounded on the words. -/
def coshf_p0w : CertifiedCoshf where
  fn := coshfFnW S "mathri_coshf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.coshf_p0w"
  sound := coshfFnW_faithful_rn inst.exp Mathri.Exp.F32.Inst.poly63 _

/-- `coshf_p0w` is faithful in every rounding mode. -/
theorem coshf_p0w_any (m : Mathri.IR.Mode) : CoshSpec32 (coshf_p0w.fn.runM m) 0 :=
  coshfFnW_faithful inst.exp Mathri.Exp.F32.Inst.poly63 _ m

def coshf_cr : CertifiedCoshfCR where
  fn := coshfFn S (exOf Mathri.TMD.coshfHard) "mathri_coshf_cr"
  theorem_ := "Mathri.Sinh.F32.Inst.coshf_cr"
  sound := coshfFn_cr inst.exp _ coshf_hard Mathri.TMD.coshf_tmd

/-- The kernel at `ax = 0` rounds to `+0` in every mode. -/
theorem tanhf_zeroW (m : Mathri.IR.Mode) :
    Mathri.F32.rndWF (tanhKerM m S 0#32) = ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> float_decide [tanhKerM, sinhKerM, coshKerM, shEPM, shENM, shPolyM, S]

/-- The faithful function, in every rounding mode. -/
def tanhf_p0 : CertifiedTanhf where
  fn := tanhfFnW S "mathri_tanhf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.Inst.tanhf_p0"
  sound := tanhfFnW_faithful_rn inst Mathri.Exp.F32.Inst.poly63 _ (tanhf_zeroW _)

/-- `tanhf_p0` is faithful in every rounding mode. -/
theorem tanhf_p0_any (m : Mathri.IR.Mode) : TanhSpec32 (tanhf_p0.fn.runM m) 0 :=
  tanhfFnW_faithful inst Mathri.Exp.F32.Inst.poly63 _ m (tanhf_zeroW m)

/-- The hash of the exceptions of `tanhf_cr` (`tools/exhash.py --list tanhfHard`). -/
def tanhfH : Mathri.IR.ExHash := ⟨0xa4fd5d0d#32, 4⟩

private theorem tanhfH_ok : tanhfH.use (exOf Mathri.TMD.tanhfHard) = true := by decide +kernel

def tanhf_cr : CertifiedTanhfCR where
  fn := tanhfFn S (exOf Mathri.TMD.tanhfHard) "mathri_tanhf_cr" tanhfH
  theorem_ := "Mathri.Sinh.F32.Inst.tanhf_cr"
  sound := tanhfFn_cr inst _ tanhf_hard Mathri.TMD.tanhf_tmd tanhf_zero

end Mathri.Sinh.F32.Inst
