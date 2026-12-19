/-
`mathri_sinhf_p0_any`, `mathri_coshf_p0` and `mathri_tanhf_p0_any`: faithful in every rounding
mode with no axiom, with FMA (`sinhf_p0`, `coshf_p0`, `tanhf_p0` and their `…_any`), and the
FMA-free `mathri_<f>_p0_any` (`…_p0NoFma`, `…_p0NoFma_any`). The faster
`Mathri.Sinh.F32.P0.NoFma.Inst` programs, proved in round-to-nearest, run these in the other modes:
as `mathri_sinhf_p0` and `mathri_tanhf_p0` with FMA and without, as `mathri_coshf_p0` without FMA
(with FMA, `mathri_coshf_p0` is `coshf_p0` itself: the call outside round-to-nearest cost its SPMD
versions more than 10% there). All have the words of `Mathri.Sinh.F32.Inst`, and the last
rounding `Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words in the other modes
(`Mathri.Sinh.F32.P0.Spec`, `Mathri.Sinh.F32.P0.TanhSpec`).
-/
module

public import Mathri.Sinh.F32.Inst
public import Mathri.Sinh.F32.P0.TanhSpec

@[expose] public section

namespace Mathri.Sinh.F32.P0.Inst

open FloatLib.Floats Mathri.Sinh Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.Sinh.F32.Inst

set_option maxRecDepth 100000

/-- The kernels at `ax = 0` round to `+0` in every mode. -/
theorem sinhf_zero (m : Mathri.IR.Mode) :
    Mathri.F32.rndBF m (sinhKerGM m (efKerFmaM m S.E) (shPolyFmaM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> float_decide [Mathri.F32.rndBF, sinhKerGM, shPolyFmaM, S]

theorem sinhf_zeroB (m : Mathri.IR.Mode) :
    Mathri.F32.rndBF m (sinhKerGM m (efKerM m S.E) (shPolyM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> float_decide [Mathri.F32.rndBF, sinhKerGM, shPolyM, S]

theorem tanhf_zero (m : Mathri.IR.Mode) :
    Mathri.F32.rndBF m (tanhKerGM m (efKerFmaM m S.E) (shPolyFmaM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> float_decide [Mathri.F32.rndBF, tanhKerGM, sinhKerGM, coshKerGM, shPolyFmaM, S]

theorem tanhf_zeroB (m : Mathri.IR.Mode) :
    Mathri.F32.rndBF m (tanhKerGM m (efKerM m S.E) (shPolyM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> float_decide [Mathri.F32.rndBF, tanhKerGM, sinhKerGM, coshKerGM, shPolyM, S]

/-- A program faithful in every mode is in round-to-nearest. -/
theorem rn {P : (Binary32 → Binary32) → ℤ → Prop} {f : Mathri.IR.Fn1}
    (h : P (f.runM .nearest) 0) : P f.run 0 := by
  rwa [show f.runM .nearest = f.run from funext (Mathri.IR.Fn1.runM_nearest _)] at h

/-- `sinhf_p0` with FMA, faithful in every rounding mode. -/
def sinhf_p0 : CertifiedSinhf where
  fn := sinhfFnFma S "mathri_sinhf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.Inst.sinhf_p0"
  sound := rn (sinhfFnFma_faithful inst Mathri.Exp.F32.Inst.poly63 _ _ (sinhf_zero _))

/-- `sinhf_p0` is faithful in every rounding mode. -/
theorem sinhf_p0_any (m : Mathri.IR.Mode) : SinhSpec32 (sinhf_p0.fn.runM m) 0 :=
  sinhfFnFma_faithful inst Mathri.Exp.F32.Inst.poly63 _ m (sinhf_zero m)

/-- The FMA-free variant of `sinhf_p0`. -/
def sinhf_p0NoFma : CertifiedSinhf where
  fn := sinhfFnB S "mathri_sinhf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.Inst.sinhf_p0NoFma"
  sound := rn (sinhfFnB_faithful inst Mathri.Exp.F32.Inst.poly63 _ _ (sinhf_zeroB _))

/-- `sinhf_p0NoFma` is faithful in every rounding mode. -/
theorem sinhf_p0NoFma_any (m : Mathri.IR.Mode) : SinhSpec32 (sinhf_p0NoFma.fn.runM m) 0 :=
  sinhfFnB_faithful inst Mathri.Exp.F32.Inst.poly63 _ m (sinhf_zeroB m)

/-- `coshf_p0` with FMA, faithful in every rounding mode. -/
def coshf_p0 : CertifiedCoshf where
  fn := coshfFnFma S "mathri_coshf_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.Inst.coshf_p0"
  sound := rn (coshfFnFma_faithful inst.exp Mathri.Exp.F32.Inst.poly63 _ _)

/-- `coshf_p0` is faithful in every rounding mode. -/
theorem coshf_p0_any (m : Mathri.IR.Mode) : CoshSpec32 (coshf_p0.fn.runM m) 0 :=
  coshfFnFma_faithful inst.exp Mathri.Exp.F32.Inst.poly63 _ m

/-- The FMA-free variant of `coshf_p0`. -/
def coshf_p0NoFma : CertifiedCoshf where
  fn := coshfFnB S "mathri_coshf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.Inst.coshf_p0NoFma"
  sound := rn (coshfFnB_faithful inst.exp Mathri.Exp.F32.Inst.poly63 _ _)

/-- `coshf_p0NoFma` is faithful in every rounding mode. -/
theorem coshf_p0NoFma_any (m : Mathri.IR.Mode) : CoshSpec32 (coshf_p0NoFma.fn.runM m) 0 :=
  coshfFnB_faithful inst.exp Mathri.Exp.F32.Inst.poly63 _ m

/-- `tanhf_p0` with FMA, faithful in every rounding mode. -/
def tanhf_p0 : CertifiedTanhf where
  fn := tanhfFnFma S "mathri_tanhf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.Inst.tanhf_p0"
  sound := rn (tanhfFnFma_faithful inst Mathri.Exp.F32.Inst.poly63 _ _ (tanhf_zero _))

/-- `tanhf_p0` is faithful in every rounding mode. -/
theorem tanhf_p0_any (m : Mathri.IR.Mode) : TanhSpec32 (tanhf_p0.fn.runM m) 0 :=
  tanhfFnFma_faithful inst Mathri.Exp.F32.Inst.poly63 _ m (tanhf_zero m)

/-- The FMA-free variant of `tanhf_p0`. -/
def tanhf_p0NoFma : CertifiedTanhf where
  fn := tanhfFnB S "mathri_tanhf_p0_any"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.Inst.tanhf_p0NoFma"
  sound := rn (tanhfFnB_faithful inst Mathri.Exp.F32.Inst.poly63 _ _ (tanhf_zeroB _))

/-- `tanhf_p0NoFma` is faithful in every rounding mode. -/
theorem tanhf_p0NoFma_any (m : Mathri.IR.Mode) : TanhSpec32 (tanhf_p0NoFma.fn.runM m) 0 :=
  tanhfFnB_faithful inst Mathri.Exp.F32.Inst.poly63 _ m (tanhf_zeroB m)

end Mathri.Sinh.F32.P0.Inst
