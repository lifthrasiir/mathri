/-
`mathri_sinh_in`, `mathri_cosh_in` and `mathri_tanh_in`: strict enclosures of the binary64 `sinh`,
`cosh` and `tanh` on every input. The fast paths of the `cr` versions with the test of
`Mathri.Sinh.zStepW` on the binary64 `exp`'s kernel (`Mathri.Exp.F64.Inst.E`), and the accurate
paths truncating; without FMA (`…NoFma`), the kernel of `exp` without FMA and Dekker's square, and
for `tanh` the FMA-free polynomial and quotient of `cr`. `tanh`'s accurate path runs in `atan`'s
fixed point (`Mathri.Atan.F64.CR.AccData.D`). Axioms: `Mathri.TMD.sinh_in_tmd`,
`Mathri.TMD.cosh_in_tmd`, `Mathri.TMD.tanh_in_tmd`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.IN.CoshSpec
public import Mathri.Sinh.F64.IN.SinhSpec
public import Mathri.Sinh.F64.IN.TanhSpec
public import Mathri.Atan.F64.CR.Inst
public import Mathri.Exp.F64.Inst
public import Mathri.Exp2.F64.Inst
import Mathri.Exp.F64.NoFma
import Mathri.Exp.F64.NoFma.Kernel
import Mathri.F64.Dekker
public import Mathri.Sinh.F64.NoFma

@[expose] public section

namespace Mathri.Sinh.F64.IN.Inst

open Mathri.Sinh Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000 in
set_option compiler.extract_closed false in
/-- `mathri_cosh_in`. -/
def cosh_in : CertifiedCoshIn where
  fn := coshInFnG (efKer64FIR Mathri.Exp.F64.Inst.E) fmaLoIR Mathri.Exp.F64.Inst.I
    Mathri.Exp2.F64.Data.D "mathri_cosh_in"
  theorem_ := "Mathri.Sinh.F64.IN.Inst.cosh_in"
  sound := coshInFnG_spec (chInFastIR_fma (efKer64FIR_Eval _))
    (fun _ hx hl hhi => efKer64F_spec Mathri.Exp.F64.Inst.inst hx hl hhi) fmaSq_good
    Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

set_option compiler.extract_closed false in
/-- `mathri_cosh_in` without FMA. -/
def cosh_inNoFma : CertifiedCoshIn where
  fn := coshInFnG (efnKer64IR Mathri.Exp.F64.Inst.En) dkLoIR Mathri.Exp.F64.Inst.I
    Mathri.Exp2.F64.Data.D "mathri_cosh_in"
  theorem_ := "Mathri.Sinh.F64.IN.Inst.cosh_inNoFma"
  sound := coshInFnG_spec (chInFastIR_dk (efnKer64IR_Eval _))
    (fun _ hx hl hhi => efnKer64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN hx hl hhi)
    nfSq_good Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

set_option compiler.extract_closed false in
/-- `mathri_sinh_in`. -/
def sinh_in : CertifiedSinhIn where
  fn := sinhInFnG (efKer64FIR Mathri.Exp.F64.Inst.E) fmaLoIR Mathri.Exp.F64.Inst.I
    Mathri.Exp2.F64.Data.D "mathri_sinh_in"
  theorem_ := "Mathri.Sinh.F64.IN.Inst.sinh_in"
  sound := sinhInFnG_spec (shInFastIR_fma (efKer64FIR_Eval _))
    (fun _ hx hl hhi => efKer64F_spec Mathri.Exp.F64.Inst.inst hx hl hhi) fmaSq_good
    Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

set_option compiler.extract_closed false in
/-- `mathri_sinh_in` without FMA. -/
def sinh_inNoFma : CertifiedSinhIn where
  fn := sinhInFnG (efnKer64IR Mathri.Exp.F64.Inst.En) dkLoIR Mathri.Exp.F64.Inst.I
    Mathri.Exp2.F64.Data.D "mathri_sinh_in"
  theorem_ := "Mathri.Sinh.F64.IN.Inst.sinh_inNoFma"
  sound := sinhInFnG_spec (shInFastIR_dk (efnKer64IR_Eval _))
    (fun _ hx hl hhi => efnKer64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN hx hl hhi)
    nfSq_good Mathri.Exp.F64.Inst.instI Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK _

set_option compiler.extract_closed false in
/-- `mathri_tanh_in`. -/
def tanh_in : CertifiedTanhIn where
  fn := tanhInFnG (efKer64FIR Mathri.Exp.F64.Inst.E) thPolyInIR thDiv1InIR Mathri.Exp.F64.Inst.I
    Mathri.Exp2.F64.Data.D Mathri.Atan.F64.CR.AccData.D "mathri_tanh_in"
  theorem_ := "Mathri.Sinh.F64.IN.Inst.tanh_in"
  sound := tanhInFnG_spec (thInFastIR_fma (efKer64FIR_Eval _))
    (fun _ hx hl hhi => efKer64F_spec Mathri.Exp.F64.Inst.inst hx hl hhi)
    (fun _ fa h0 h1 => thPolyIn_spec fa h0 h1) thDiv1In_good Mathri.Exp.F64.Inst.instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst
    Mathri.Atan.F64.CR.Inst.lin _

set_option compiler.extract_closed false in
/-- `mathri_tanh_in` without FMA. -/
def tanh_inNoFma : CertifiedTanhIn where
  fn := tanhInFnG (efnKer64IR Mathri.Exp.F64.Inst.En) nfThPolyInIR nfThDivInIR Mathri.Exp.F64.Inst.I
    Mathri.Exp2.F64.Data.D Mathri.Atan.F64.CR.AccData.D "mathri_tanh_in"
  theorem_ := "Mathri.Sinh.F64.IN.Inst.tanh_inNoFma"
  sound := tanhInFnG_spec (thInFastIR_nf (efnKer64IR_Eval _))
    (fun _ hx hl hhi => efnKer64_spec Mathri.Exp.F64.Inst.inst Mathri.Exp.F64.Inst.instN hx hl hhi)
    (fun _ fa h0 h1 => nfThPolyIn_spec fa h0 h1) nfThDivIn_good Mathri.Exp.F64.Inst.instI
    Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK Mathri.Atan.F64.CR.AccData.inst
    Mathri.Atan.F64.CR.Inst.lin _

end Mathri.Sinh.F64.IN.Inst
