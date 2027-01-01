/-
The optional target `MathriTMD`: the table-maker's-dilemma axioms that are proved, though too costly
to prove in the default build. Each theorem here has the type of its axiom (`type_of%`), so a change
to the axiom breaks this target, and each correctly rounded function that rests on such an axiom is
restated with the proof in its place: `#print axioms` on these shows only Lean's standard three.

The README marks these axioms in parentheses. Build with

    python tools/buildpar.py --root MathriTMD

(a plain `lake build MathriTMD` starts every certificate at once, past the memory cap).
-/
import Mathri.Exp2.F32.CR.TMDProof
import Mathri.Exp2.F32.CR.Gen
import Mathri.Exp2.F32.Inst
import Mathri.Exp2.F32.IN.TMDProof
import Mathri.Exp2.F32.IN.Gen
import Mathri.Exp2.F32.IN.GenTab
import Mathri.Exp2.F32.IN.NoFma
import Mathri.Exp.F32.CR.TMDProof
import Mathri.Exp.F32.CR.Gen
import Mathri.Exp.F32.Inst
import Mathri.Exp.F32.IN.TMDProof
import Mathri.Exp.F32.IN.Gen
import Mathri.Exp.F32.IN.GenTab
import Mathri.Exp.F32.IN.NoFma
import Mathri.Log.F32.CR.CellPoly.TMDProof
import Mathri.Log.F32.CR.CellPoly.Gen
import Mathri.Log.F32.Inst
import Mathri.Log.F32.IN.TMDProof
import Mathri.Log.F32.IN.Gen
import Mathri.Log2.F32.CR.CellPoly.TMDProof
import Mathri.Log2.F32.CR.CellPoly.Gen
import Mathri.Log2.F32.Inst
import Mathri.Log2.F32.IN.TMDProof
import Mathri.Log2.F32.IN.Gen
import Mathri.Asinh.F32.CR.TMDProof
import Mathri.Asinh.F32.Inst
import Mathri.Sinh.F32.CR.TMDProof
import Mathri.Sinh.F32.Inst
import Mathri.Sinh.F32.CR.CellPoly.TMDProof
import Mathri.Sinh.F32.CR.CellPoly.GenSinh
import Mathri.Sinh.F32.CR.CellPoly.GenCosh
import Mathri.Sinh.F32.CR.CellPoly.GenTanh
import Mathri.Sinh.F32.IN.Inst
import Mathri.Asinh.F32.CR.CellPoly.TMDProof
import Mathri.Asinh.F32.CR.CellPoly.Inst
import Mathri.Asinh.F32.CR.CellPoly.FmaInst
import Mathri.Asinh.F32.IN.Inst
import Mathri.Atan.F32.CR.CellPoly.Gen
import Mathri.Atan.F32.IN.Gen
import Mathri.Atan.F32.CR.CellPoly.AsinGen
import Mathri.Atan.F32.CR.CellPoly.AcosGen
import Mathri.Atan.F32.CR.CellPoly.SqAsinGen
import Mathri.Atan.F32.CR.CellPoly.SqAcosGen
import Mathri.Atan.F32.CR.CellPoly.TMDProofAtan
import Mathri.Atan.F32.CR.CellPoly.TMDProofAsin
import Mathri.Atan.F32.CR.CellPoly.TMDProofAcos
import Mathri.Pi.F32.CR.TMDPi
import Mathri.Pi.F32.CR.TMDTan
import Mathri.Pi.F32.CR.CellPoly.TMDProofPi
import Mathri.Pi.F32.CR.CellPoly.TMDProofTan
import Mathri.Pi.F32.Inst
import Mathri.Sin.F32.CR.TMDProof
import Mathri.Sin.F32.CR.Gen
import Mathri.Sin.F32.CR.CellPoly.TMDProof
import Mathri.Sin.F32.CR.CellPoly.Gen
import Mathri.Cos.F32.CR.TMDProof
import Mathri.Cos.F32.CR.Gen
import Mathri.Cos.F32.CR.CellPoly.TMDProof
import Mathri.Cos.F32.CR.CellPoly.Gen
import Mathri.Tan.F32.CR.TMDProof
import Mathri.Tan.F32.Inst
import Mathri.Tan.F32.CR.CellPoly.TMDProof
import Mathri.Tan.F32.CR.CellPoly.Gen

namespace MathriTMD

/-- `Mathri.TMD.exp2f_cell`, proved (`Mathri.Exp2.F32.CR.TMDProof`). -/
theorem exp2f_cell : type_of% Mathri.TMD.exp2f_cell := Mathri.TMD.exp2f_cell_proved

/-- `mathri_exp2f_cr` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem exp2f_cr (m : Mathri.IR.Mode) :
    Mathri.Exp2.Exp2Spec32RM m (Mathri.Exp2.F32.CR.Gen.fn.runM m) :=
  Mathri.Exp2.e2CPFn_spec Mathri.Exp2.F32.CR.Gen.ok exp2f_cell Mathri.Exp2.F32.CR.Gen.hashOK _ m

/-- `Mathri.TMD.exp2f_in_tmd`, proved (`Mathri.Exp2.F32.IN.TMDProof`). -/
theorem exp2f_in_tmd : type_of% Mathri.TMD.exp2f_in_tmd := Mathri.TMD.exp2f_in_tmd_proved

/-- The slow path of `mathri_exp2f_in` encloses `2^x` strictly in every rounding mode, with no axiom
beyond Lean's. -/
theorem exp2f_in_slow (m : Mathri.IR.Mode) :
    Mathri.Exp2.Exp2Spec32In (Mathri.Exp2.F32.IN.Gen.fn.runM m) :=
  Mathri.Exp2.e2InCPFn_spec Mathri.Exp2.F32.CR.Gen.ok exp2f_cell Mathri.Exp2.F32.IN.Gen.excOK
    Mathri.Exp2.F32.IN.Gen.cover Mathri.Exp2.F32.IN.Gen.hashOK _ m

/-- `mathri_exp2f_in` encloses `2^x` strictly in every rounding mode, with no axiom beyond Lean's. -/
theorem exp2f_in (m : Mathri.IR.Mode) :
    Mathri.Exp2.Exp2Spec32In (Mathri.Exp2.F32.IN.GenTab.fn.runM m) :=
  Mathri.Exp2.F32.IN.GenTab.spec_of exp2f_cell exp2f_in_slow m

/-- As `exp2f_in`, for the program without FMA. -/
theorem exp2f_in_noFma (m : Mathri.IR.Mode) :
    Mathri.Exp2.Exp2Spec32In (Mathri.Exp2.F32.IN.NoFma.fn.runM m) :=
  Mathri.Exp2.F32.IN.NoFma.spec_of exp2f_in_slow m

/-- `Mathri.TMD.expf_cell`, proved (`Mathri.Exp.F32.CR.TMDProof`). -/
theorem expf_cell : type_of% Mathri.TMD.expf_cell := Mathri.TMD.expf_cell_proved

/-- `mathri_expf_cr` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem expf_cr (m : Mathri.IR.Mode) :
    Mathri.Exp.ExpSpec32RM m (Mathri.Exp.F32.CR.Gen.fn.runM m) :=
  Mathri.Exp.efCPFn_spec Mathri.Exp.F32.CR.Gen.ok expf_cell
    Mathri.Exp.F32.CR.Gen.hashOK _ m

/-- `Mathri.TMD.expf_in_tmd`, proved (`Mathri.Exp.F32.IN.TMDProof`). -/
theorem expf_in_tmd : type_of% Mathri.TMD.expf_in_tmd := Mathri.TMD.expf_in_tmd_proved

/-- The slow path of `mathri_expf_in` encloses `e^x` strictly in every rounding mode, with no axiom
beyond Lean's. -/
theorem expf_in_slow (m : Mathri.IR.Mode) :
    Mathri.Exp.ExpSpec32In (Mathri.Exp.F32.IN.Gen.fn.runM m) :=
  Mathri.Exp.efInCPFn_spec Mathri.Exp.F32.CR.Gen.ok expf_cell Mathri.Exp.F32.IN.Gen.excOK
    Mathri.Exp.F32.IN.Gen.cover Mathri.Exp.F32.IN.Gen.hashOK _ m

/-- `mathri_expf_in` encloses `e^x` strictly in every rounding mode, with no axiom beyond Lean's. -/
theorem expf_in (m : Mathri.IR.Mode) :
    Mathri.Exp.ExpSpec32In (Mathri.Exp.F32.IN.GenTab.fn.runM m) :=
  Mathri.Exp.F32.IN.GenTab.spec_of expf_cell expf_in_slow m

/-- As `expf_in`, for the program without FMA. -/
theorem expf_in_noFma (m : Mathri.IR.Mode) :
    Mathri.Exp.ExpSpec32In (Mathri.Exp.F32.IN.NoFma.fn.runM m) :=
  Mathri.Exp.F32.IN.NoFma.spec_of expf_in_slow m

/-- `Mathri.TMD.logf_cell`, proved (`Mathri.Log.F32.CR.CellPoly.TMDProof`). -/
theorem logf_cell : type_of% Mathri.TMD.logf_cell := Mathri.TMD.logf_cell_proved

/-- `mathri_logf_cr` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem logf_cr (m : Mathri.IR.Mode) :
    Mathri.Log.LogSpec32RM m (Mathri.Log.F32.CR.CellPoly.Gen.fn.runM m) :=
  Mathri.Log.lcpFnE_spec Mathri.Log.F32.CR.CellPoly.Gen.ok Mathri.Log.F32.CR.CellPoly.Gen.hashOK
    logf_cell _ m

/-- `Mathri.TMD.logf_in_tmd`, proved (`Mathri.Log.F32.IN.TMDProof`). -/
theorem logf_in_tmd : type_of% Mathri.TMD.logf_in_tmd := Mathri.TMD.logf_in_tmd_proved

/-- `mathri_logf_in` encloses `log x` strictly in every rounding mode, with no axiom beyond Lean's. -/
theorem logf_in (m : Mathri.IR.Mode) :
    Mathri.Log.LogSpec32In (Mathri.Log.F32.IN.Gen.fn.runM m) :=
  Mathri.Log.F32.IN.Gen.spec_of (Mathri.Log.lInCPFn_spec Mathri.Log.F32.CR.CellPoly.Gen.ok logf_cell
    Mathri.Log.F32.IN.Inst.excOK Mathri.Log.F32.IN.Inst.cover Mathri.Log.F32.IN.Inst.hashOK _ m)

/-- `Mathri.TMD.log2f_cell`, proved (`Mathri.Log2.F32.CR.CellPoly.TMDProof`). -/
theorem log2f_cell : type_of% Mathri.TMD.log2f_cell := Mathri.TMD.log2f_cell_proved

/-- `mathri_log2f_cr` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem log2f_cr (m : Mathri.IR.Mode) :
    Mathri.Log2.Log2Spec32RM m (Mathri.Log2.F32.CR.CellPoly.Gen.fn.runM m) :=
  Mathri.Log2.lcpFn_spec Mathri.Log2.F32.CR.CellPoly.Gen.ok Mathri.Log2.F32.CR.CellPoly.Gen.hashOK
    log2f_cell _ m

/-- `Mathri.TMD.log2f_in_tmd`, proved (`Mathri.Log2.F32.IN.TMDProof`). -/
theorem log2f_in_tmd : type_of% Mathri.TMD.log2f_in_tmd := Mathri.TMD.log2f_in_tmd_proved

/-- `mathri_log2f_in` encloses `log2 x` strictly in every rounding mode, with no axiom beyond
Lean's. -/
theorem log2f_in (m : Mathri.IR.Mode) :
    Mathri.Log2.Log2Spec32In (Mathri.Log2.F32.IN.Gen.fn.runM m) :=
  Mathri.Log2.F32.IN.Gen.spec_of (Mathri.Log2.l2InCPFn_spec Mathri.Log2.F32.CR.CellPoly.Gen.ok
    log2f_cell Mathri.Log2.F32.IN.Inst.excOK Mathri.Log2.F32.IN.Inst.cover Mathri.Log2.F32.IN.Inst.hashOK
    _ m)

/-- `Mathri.TMD.sinhf_tmd`, proved (`Mathri.Sinh.F32.CR.TMDProof`). -/
theorem sinhf_tmd : type_of% Mathri.TMD.sinhf_tmd := Mathri.TMD.sinhf_tmd_proved

/-- `mathri_sinhf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem sinhf_cr : Mathri.Sinh.SinhSpec32CR
    (Mathri.Sinh.sinhfFn Mathri.Sinh.F32.Inst.S (Mathri.Atan.exOf Mathri.TMD.sinhfHard)
      "mathri_sinhf_cr").run :=
  Mathri.Sinh.sinhfFn_cr Mathri.Sinh.F32.Inst.inst _ Mathri.Sinh.F32.Inst.sinhf_hard sinhf_tmd
    Mathri.Sinh.F32.Inst.sinhf_zero

/-- `Mathri.TMD.coshf_tmd`, proved (`Mathri.Sinh.F32.CR.TMDProof`). -/
theorem coshf_tmd : type_of% Mathri.TMD.coshf_tmd := Mathri.TMD.coshf_tmd_proved

/-- `mathri_coshf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem coshf_cr : Mathri.Sinh.CoshSpec32CR
    (Mathri.Sinh.coshfFn Mathri.Sinh.F32.Inst.S (Mathri.Atan.exOf Mathri.TMD.coshfHard)
      "mathri_coshf_cr").run :=
  Mathri.Sinh.coshfFn_cr Mathri.Sinh.F32.Inst.inst.exp _ Mathri.Sinh.F32.Inst.coshf_hard coshf_tmd

/-- `Mathri.TMD.tanhf_tmd`, proved (`Mathri.Sinh.F32.CR.TMDProof`). -/
theorem tanhf_tmd : type_of% Mathri.TMD.tanhf_tmd := Mathri.TMD.tanhf_tmd_proved

/-- `mathri_tanhf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem tanhf_cr : Mathri.Sinh.TanhSpec32CR
    (Mathri.Sinh.tanhfFn Mathri.Sinh.F32.Inst.S (Mathri.Atan.exOf Mathri.TMD.tanhfHard)
      "mathri_tanhf_cr").run :=
  Mathri.Sinh.tanhfFn_cr Mathri.Sinh.F32.Inst.inst _ Mathri.Sinh.F32.Inst.tanhf_hard tanhf_tmd
    Mathri.Sinh.F32.Inst.tanhf_zero

/-- `Mathri.TMD.sinhf_cell`, proved (`Mathri.Sinh.F32.CR.CellPoly.TMDProof`). -/
theorem sinhf_cell : type_of% Mathri.TMD.sinhf_cell := Mathri.TMD.sinhf_cell_proved

/-- The CellPoly `mathri_sinhf_cr` is correctly rounded in every rounding mode, with no axiom beyond
Lean's. -/
theorem sinhf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Sinh.SinhSpec32RM m (Mathri.Sinh.F32.CR.CellPoly.GenSinh.fn.runM m) :=
  Mathri.Sinh.hcpSinhFn_spec Mathri.Sinh.F32.CR.CellPoly.GenSinh.ok sinhf_cell
    Mathri.Sinh.F32.CR.CellPoly.GenSinh.hashOK _ m

/-- `Mathri.TMD.coshf_cell`, proved (`Mathri.Sinh.F32.CR.CellPoly.TMDProof`). -/
theorem coshf_cell : type_of% Mathri.TMD.coshf_cell := Mathri.TMD.coshf_cell_proved

/-- The CellPoly `mathri_coshf_cr` is correctly rounded in every rounding mode, with no axiom beyond
Lean's. -/
theorem coshf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Sinh.CoshSpec32RM m (Mathri.Sinh.F32.CR.CellPoly.GenCosh.fn.runM m) :=
  Mathri.Sinh.hcpCoshFn_spec Mathri.Sinh.F32.CR.CellPoly.GenCosh.ok coshf_cell
    Mathri.Sinh.F32.CR.CellPoly.GenCosh.hashOK _ m

/-- `Mathri.TMD.tanhf_cell`, proved (`Mathri.Sinh.F32.CR.CellPoly.TMDProof`). -/
theorem tanhf_cell : type_of% Mathri.TMD.tanhf_cell := Mathri.TMD.tanhf_cell_proved

/-- The CellPoly `mathri_tanhf_cr` is correctly rounded in every rounding mode, with no axiom beyond
Lean's. -/
theorem tanhf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Sinh.TanhSpec32RM m (Mathri.Sinh.F32.CR.CellPoly.GenTanh.fn.runM m) :=
  Mathri.Sinh.hcpTanhFn_spec Mathri.Sinh.F32.CR.CellPoly.GenTanh.ok tanhf_cell
    Mathri.Sinh.F32.CR.CellPoly.GenTanh.hashOK _ m

/-- `mathri_tanhf_in` encloses `tanh x` strictly in every rounding mode, with no axiom beyond
Lean's. -/
theorem tanhf_in (m : Mathri.IR.Mode) :
    Mathri.Sinh.TanhSpec32In (Mathri.Sinh.F32.IN.Inst.T.fn.runM m) :=
  Mathri.Sinh.hcpInTanhFn_spec Mathri.Sinh.F32.CR.CellPoly.GenTanh.ok tanhf_cell
    Mathri.Sinh.F32.IN.Inst.T.exc Mathri.Sinh.F32.IN.Inst.T.cov Mathri.Sinh.F32.IN.Inst.T.same
    Mathri.Sinh.F32.CR.CellPoly.GenTanh.hashOK _ m

/-- `Mathri.TMD.asinhf_tmd`, proved (`Mathri.Asinh.F32.CR.TMDProof`). -/
theorem asinhf_tmd : type_of% Mathri.TMD.asinhf_tmd := Mathri.TMD.asinhf_tmd_proved

/-- `mathri_asinhf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem asinhf_cr : Mathri.Asinh.AsinhSpec32CR
    (Mathri.Asinh.asinhfFn Mathri.Log2.F64.Data.W (Mathri.Atan.exOf Mathri.TMD.asinhfHard)
      "mathri_asinhf_cr").run := by
  rw [show (Mathri.Asinh.asinhfFn Mathri.Log2.F64.Data.W (Mathri.Atan.exOf Mathri.TMD.asinhfHard)
      "mathri_asinhf_cr").run = Mathri.Asinh.asinhfF Mathri.Log2.F64.Data.W
        (Mathri.Atan.exOf Mathri.TMD.asinhfHard) from funext (Mathri.Asinh.asinhfFn_run _ _ _ _)]
  exact Mathri.Asinh.asinhfG_cr
    (Mathri.Asinh.asinhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
    Mathri.Asinh.F32.Inst.asinhf_hard asinhf_tmd Mathri.Asinh.F32.Inst.asinhf_zero

/-- `Mathri.TMD.acoshf_tmd`, proved (`Mathri.Asinh.F32.CR.TMDProof`). -/
theorem acoshf_tmd : type_of% Mathri.TMD.acoshf_tmd := Mathri.TMD.acoshf_tmd_proved

/-- `mathri_acoshf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem acoshf_cr : Mathri.Asinh.AcoshSpec32CR
    (Mathri.Asinh.acoshfFn Mathri.Log2.F64.Data.W (Mathri.Atan.exOf Mathri.TMD.acoshfHard)
      "mathri_acoshf_cr").run := by
  rw [show (Mathri.Asinh.acoshfFn Mathri.Log2.F64.Data.W (Mathri.Atan.exOf Mathri.TMD.acoshfHard)
      "mathri_acoshf_cr").run = Mathri.Asinh.acoshfF Mathri.Log2.F64.Data.W
        (Mathri.Atan.exOf Mathri.TMD.acoshfHard) from funext (Mathri.Asinh.acoshfFn_run _ _ _ _)]
  exact Mathri.Asinh.acoshfG_cr
    (Mathri.Asinh.acoshKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
    Mathri.Asinh.F32.Inst.acoshf_hard acoshf_tmd

/-- `Mathri.TMD.atanhf_tmd`, proved (`Mathri.Asinh.F32.CR.TMDProof`). -/
theorem atanhf_tmd : type_of% Mathri.TMD.atanhf_tmd := Mathri.TMD.atanhf_tmd_proved

/-- `mathri_atanhf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem atanhf_cr : Mathri.Asinh.AtanhSpec32CR
    (Mathri.Asinh.atanhfFn Mathri.Log2.F64.Data.W (Mathri.Atan.exOf Mathri.TMD.atanhfHard)
      "mathri_atanhf_cr").run := by
  rw [show (Mathri.Asinh.atanhfFn Mathri.Log2.F64.Data.W (Mathri.Atan.exOf Mathri.TMD.atanhfHard)
      "mathri_atanhf_cr").run = Mathri.Asinh.atanhfF Mathri.Log2.F64.Data.W
        (Mathri.Atan.exOf Mathri.TMD.atanhfHard) from funext (Mathri.Asinh.atanhfFn_run _ _ _ _)]
  exact Mathri.Asinh.atanhfG_cr
    (Mathri.Asinh.atanhKer_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst)
    Mathri.Asinh.F32.Inst.atanhf_hard atanhf_tmd Mathri.Asinh.F32.Inst.atanhf_zero

/-- `Mathri.TMD.asinhf_cell`, proved (`Mathri.Asinh.F32.CR.CellPoly.TMDProof`). -/
theorem asinhf_cell : type_of% Mathri.TMD.asinhf_cell := Mathri.TMD.asinhf_cell_proved

/-- The CellPoly `mathri_asinhf_cr` is correctly rounded in every rounding mode, with no axiom beyond
Lean's. -/
theorem asinhf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Asinh.AsinhSpec32RM m (Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfFn.runM m) :=
  Mathri.Asinh.cpAsinhFn_spec Mathri.Asinh.F32.CR.CellPoly.Inst.asinhf_ok asinhf_cell
    Mathri.Asinh.F32.CR.CellPoly.Inst.asinhf_hashOK _ m

/-- The CellPoly `mathri_asinhf_cr` with FMA in the logarithm is correctly rounded in every rounding
mode, with no axiom beyond Lean's. -/
theorem asinhf_cell_cr_fma (m : Mathri.IR.Mode) :
    Mathri.Asinh.AsinhSpec32RM m (Mathri.Asinh.F32.CR.CellPoly.FmaInst.asinhfFn.runM m) :=
  Mathri.Asinh.cpAsinhFFn_spec Mathri.Asinh.F32.CR.CellPoly.FmaInst.asinhf_ok asinhf_cell
    Mathri.Asinh.F32.CR.CellPoly.FmaInst.asinhf_hashOK _ m

/-- `mathri_asinhf_in` encloses `arsinh x` strictly in every rounding mode, with no axiom beyond
Lean's. -/
theorem asinhf_in (m : Mathri.IR.Mode) :
    Mathri.Asinh.AsinhSpec32In (Mathri.Asinh.F32.IN.Inst.asinhFn.runM m) :=
  Mathri.Asinh.cpAsInFn_spec Mathri.Asinh.F32.CR.CellPoly.Inst.asinhf_ok asinhf_cell
    Mathri.Asinh.F32.CR.CellPoly.Inst.asinhf_hashOK _ m

/-- `Mathri.TMD.acoshf_cell`, proved (`Mathri.Asinh.F32.CR.CellPoly.TMDProof`). -/
theorem acoshf_cell : type_of% Mathri.TMD.acoshf_cell := Mathri.TMD.acoshf_cell_proved

/-- The CellPoly `mathri_acoshf_cr` is correctly rounded in every rounding mode, with no axiom beyond
Lean's. -/
theorem acoshf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Asinh.AcoshSpec32RM m (Mathri.Asinh.F32.CR.CellPoly.Inst.acoshfFn.runM m) :=
  Mathri.Asinh.cpAcoshFn_spec Mathri.Asinh.F32.CR.CellPoly.Inst.acoshf_ok acoshf_cell
    Mathri.Asinh.F32.CR.CellPoly.Inst.acoshf_hashOK _ m

/-- The CellPoly `mathri_acoshf_cr` with FMA in the logarithm is correctly rounded in every rounding
mode, with no axiom beyond Lean's. -/
theorem acoshf_cell_cr_fma (m : Mathri.IR.Mode) :
    Mathri.Asinh.AcoshSpec32RM m (Mathri.Asinh.F32.CR.CellPoly.FmaInst.acoshfFn.runM m) :=
  Mathri.Asinh.cpAcoshFFn_spec Mathri.Asinh.F32.CR.CellPoly.FmaInst.acoshf_ok acoshf_cell
    Mathri.Asinh.F32.CR.CellPoly.FmaInst.acoshf_hashOK _ m

/-- `mathri_acoshf_in` encloses `arcosh x` strictly in every rounding mode, with no axiom beyond
Lean's. -/
theorem acoshf_in (m : Mathri.IR.Mode) :
    Mathri.Asinh.AcoshSpec32In (Mathri.Asinh.F32.IN.Inst.acoshFn.runM m) :=
  Mathri.Asinh.cpAcInFn_spec Mathri.Asinh.F32.CR.CellPoly.Inst.acoshf_ok acoshf_cell
    Mathri.Asinh.F32.CR.CellPoly.Inst.acoshf_hashOK _ m

/-- `Mathri.TMD.atanhf_cell`, proved (`Mathri.Asinh.F32.CR.CellPoly.TMDProof`). -/
theorem atanhf_cell : type_of% Mathri.TMD.atanhf_cell := Mathri.TMD.atanhf_cell_proved

/-- The CellPoly `mathri_atanhf_cr` is correctly rounded in every rounding mode, with no axiom beyond
Lean's. -/
theorem atanhf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Asinh.AtanhSpec32RM m (Mathri.Asinh.F32.CR.CellPoly.Inst.atanhfFn.runM m) :=
  Mathri.Asinh.cpAtanhFn_spec Mathri.Asinh.F32.CR.CellPoly.Inst.atanhf_ok atanhf_cell
    Mathri.Asinh.F32.CR.CellPoly.Inst.atanhf_hashOK _ m

/-- The CellPoly `mathri_atanhf_cr` with FMA in the logarithm is correctly rounded in every rounding
mode, with no axiom beyond Lean's. -/
theorem atanhf_cell_cr_fma (m : Mathri.IR.Mode) :
    Mathri.Asinh.AtanhSpec32RM m (Mathri.Asinh.F32.CR.CellPoly.FmaInst.atanhfFn.runM m) :=
  Mathri.Asinh.cpAtanhFFn_spec Mathri.Asinh.F32.CR.CellPoly.FmaInst.atanhf_ok atanhf_cell
    Mathri.Asinh.F32.CR.CellPoly.FmaInst.atanhf_hashOK _ m

/-- `mathri_atanhf_in` encloses `artanh x` strictly in every rounding mode, with no axiom beyond
Lean's. -/
theorem atanhf_in (m : Mathri.IR.Mode) :
    Mathri.Asinh.AtanhSpec32In (Mathri.Asinh.F32.IN.Inst.atanhFn.runM m) :=
  Mathri.Asinh.cpAtInFn_spec Mathri.Asinh.F32.CR.CellPoly.Inst.atanhf_ok atanhf_cell
    Mathri.Asinh.F32.CR.CellPoly.Inst.atanhf_hashOK _ m

/-- `Mathri.TMD.atanf_cell`, proved (`Mathri.Atan.F32.CR.CellPoly.TMDProofAtan`). -/
theorem atanf_cell : type_of% Mathri.TMD.atanf_cell := Mathri.TMD.atanf_cell_proved

/-- `mathri_atanf_in` encloses `arctan x` strictly in every rounding mode, with no axiom beyond
Lean's. -/
theorem atanf_in (m : Mathri.IR.Mode) :
    Mathri.Atan.AtanSpec32In (Mathri.Atan.F32.IN.Gen.fn.runM m) :=
  Mathri.Atan.atInCPFn_spec Mathri.Atan.F32.CR.CellPoly.Gen.ok atanf_cell
    Mathri.Atan.F32.IN.Gen.excOK Mathri.Atan.F32.IN.Gen.cover Mathri.Atan.F32.IN.Gen.hashOK _ m

/-- `Mathri.TMD.asinf_cell`, proved (`Mathri.Atan.F32.CR.CellPoly.TMDProofAsin`). -/
theorem asinf_cell : type_of% Mathri.TMD.asinf_cell := Mathri.TMD.asinf_cell_proved

/-- `Mathri.TMD.acosf_cell`, proved (`Mathri.Atan.F32.CR.CellPoly.TMDProofAcos`). -/
theorem acosf_cell : type_of% Mathri.TMD.acosf_cell := Mathri.TMD.acosf_cell_proved

/-- `mathri_atanf_cr` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem atanf_cr (m : Mathri.IR.Mode) :
    Mathri.Atan.AtanSpec32RM m (Mathri.Atan.F32.CR.CellPoly.Gen.fn.runM m) :=
  Mathri.Atan.acpFn_spec Mathri.Atan.F32.CR.CellPoly.Gen.ok atanf_cell
    Mathri.Atan.F32.CR.CellPoly.Gen.hashOK _ m

/-- The FMA-free `mathri_asinf_cr` is correctly rounded in every mode, with no axiom beyond Lean's. -/
theorem asinf_cr (m : Mathri.IR.Mode) :
    Mathri.Atan.AsinSpec32RM m (Mathri.Atan.F32.CR.CellPoly.SqAsinGen.NoFma.fn.runM m) :=
  Mathri.Atan.asinSqCFn_spec true Mathri.Atan.F32.CR.CellPoly.SqAsinGen.NoFma.ok asinf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _ m

/-- The FMA-free `mathri_acosf_cr` is correctly rounded in every mode, with no axiom beyond Lean's. -/
theorem acosf_cr (m : Mathri.IR.Mode) :
    Mathri.Atan.AcosSpec32RM m (Mathri.Atan.F32.CR.CellPoly.SqAcosGen.NoFma.fn.runM m) :=
  Mathri.Atan.acosSqCFn_spec true Mathri.Atan.F32.CR.CellPoly.SqAcosGen.NoFma.ok acosf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _ m

/-- `mathri_asinf_cr` with FMA (the square-root kernel) is correctly rounded in every rounding mode,
with no axiom beyond Lean's. -/
theorem asinf_cr_fma (m : Mathri.IR.Mode) :
    Mathri.Atan.AsinSpec32RM m (Mathri.Atan.F32.CR.CellPoly.SqAsinGen.fn.runM m) :=
  Mathri.Atan.asinSqCFn_spec false Mathri.Atan.F32.CR.CellPoly.SqAsinGen.ok asinf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AsinGen.hashOK) _ m

/-- `mathri_acosf_cr` with FMA (the square-root kernel) is correctly rounded in every rounding mode,
with no axiom beyond Lean's. -/
theorem acosf_cr_fma (m : Mathri.IR.Mode) :
    Mathri.Atan.AcosSpec32RM m (Mathri.Atan.F32.CR.CellPoly.SqAcosGen.fn.runM m) :=
  Mathri.Atan.acosSqCFn_spec false Mathri.Atan.F32.CR.CellPoly.SqAcosGen.ok acosf_cell
    (Or.inr Mathri.Atan.F32.CR.CellPoly.AcosGen.hashOK) _ m

/-- `Mathri.TMD.sinpif_tmd`, proved (`Mathri.Pi.F32.CR.TMDPi`). -/
theorem sinpif_tmd : type_of% Mathri.TMD.sinpif_tmd := Mathri.TMD.sinpif_tmd_proved

/-- `mathri_sinpif_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem sinpif_cr : Mathri.Pi.PiSpec32 .sin
    (Mathri.Pi.pfFn Mathri.Sin.F32.CR.Gen.W .sin (Mathri.Pi.pfEx Mathri.TMD.sinpifHard)
      "mathri_sinpif_cr").run none :=
  Mathri.Pi.pfFn_spec (p := none) ⟨Mathri.Pi.F32.Inst.inst, Mathri.Pi.F32.Inst.sn, Mathri.Pi.F32.Inst.cs,
    Mathri.Pi.F32.Inst.zero_ok, Mathri.Pi.F32.Inst.sin_hard_ok, sinpif_tmd⟩ _

/-- `Mathri.TMD.cospif_tmd`, proved (`Mathri.Pi.F32.CR.TMDPi`). -/
theorem cospif_tmd : type_of% Mathri.TMD.cospif_tmd := Mathri.TMD.cospif_tmd_proved

/-- `mathri_cospif_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem cospif_cr : Mathri.Pi.PiSpec32 .cos
    (Mathri.Pi.pfFn Mathri.Sin.F32.CR.Gen.W .cos (Mathri.Pi.pfEx Mathri.TMD.cospifHard)
      "mathri_cospif_cr").run none :=
  Mathri.Pi.pfFn_spec (p := none) ⟨Mathri.Pi.F32.Inst.inst, Mathri.Pi.F32.Inst.sn, Mathri.Pi.F32.Inst.cs,
    Mathri.Pi.F32.Inst.zero_ok, Mathri.Pi.F32.Inst.cos_hard_ok, cospif_tmd⟩ _

/-- `Mathri.TMD.tanpif_tmd`, proved (`Mathri.Pi.F32.CR.TMDTan`). -/
theorem tanpif_tmd : type_of% Mathri.TMD.tanpif_tmd := Mathri.TMD.tanpif_tmd_proved

/-- `mathri_tanpif_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem tanpif_cr : Mathri.Pi.PiSpec32 .tan
    (Mathri.Pi.pfFn Mathri.Sin.F32.CR.Gen.W .tan (Mathri.Pi.pfEx Mathri.TMD.tanpifHard)
      "mathri_tanpif_cr").run none :=
  Mathri.Pi.pfFn_spec (p := none) ⟨Mathri.Pi.F32.Inst.inst, Mathri.Pi.F32.Inst.sn, Mathri.Pi.F32.Inst.cs,
    Mathri.Pi.F32.Inst.zero_ok, Mathri.Pi.F32.Inst.tan_hard_ok, tanpif_tmd⟩ _

/-- `Mathri.TMD.sinpif_cell`, proved (`Mathri.Pi.F32.CR.CellPoly.TMDProofPi`). -/
theorem sinpif_cell : type_of% Mathri.TMD.sinpif_cell := Mathri.TMD.sinpif_cell_proved

/-- `Mathri.TMD.cospif_cell`, proved (`Mathri.Pi.F32.CR.CellPoly.TMDProofPi`). -/
theorem cospif_cell : type_of% Mathri.TMD.cospif_cell := Mathri.TMD.cospif_cell_proved

/-- `Mathri.TMD.tanpif_cell`, proved (`Mathri.Pi.F32.CR.CellPoly.TMDProofTan`). -/
theorem tanpif_cell : type_of% Mathri.TMD.tanpif_cell := Mathri.TMD.tanpif_cell_proved

/-- `Mathri.TMD.sinf_tmd`, proved (`Mathri.Sin.F32.CR.TMDProof`). -/
theorem sinf_tmd : type_of% Mathri.TMD.sinf_tmd := Mathri.TMD.sinf_tmd_proved

/-- `mathri_sinf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem sinf_cr : Mathri.Sin.SinSpecCR
    (Mathri.Sin.crFn Mathri.Sin.F32.CR.Gen.W "mathri_sinf_cr").run :=
  Mathri.Sin.crFn_spec Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W "mathri_sinf_cr"
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos sinf_tmd Mathri.Sin.F32.CR.Gen.hard_ok

/-- `Mathri.TMD.cosf_tmd`, proved (`Mathri.Cos.F32.CR.TMDProof`). -/
theorem cosf_tmd : type_of% Mathri.TMD.cosf_tmd := Mathri.TMD.cosf_tmd_proved

/-- `mathri_cosf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem cosf_cr : Mathri.Cos.CosSpecCR
    (Mathri.Cos.crCosFn Mathri.Cos.F32.CR.Gen.W "mathri_cosf_cr").run :=
  Mathri.Cos.crCosFn_spec Mathri.Sin.F32.CR.Gen.P Mathri.Cos.F32.CR.Gen.W "mathri_cosf_cr"
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Cos.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos cosf_tmd Mathri.Cos.F32.CR.Gen.hard_ok

/-- `Mathri.TMD.sinf_cell`, proved (`Mathri.Sin.F32.CR.CellPoly.TMDProof`). -/
theorem sinf_cell : type_of% Mathri.TMD.sinf_cell := Mathri.TMD.sinf_cell_proved

/-- The CellPoly `sinf` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem sinf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Sin.SinSpec32RM m (Mathri.Sin.F32.CR.CellPoly.Gen.fn.runM m) := by
  rw [show Mathri.Sin.F32.CR.CellPoly.Gen.fn.runM m = Mathri.Sin.scpF m false
      Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E from funext fun x =>
    Mathri.Sin.scpFn_runM m false _ Mathri.Sin.F32.CR.CellPoly.Gen.hashOK _ x]
  exact Mathri.Sin.scpF_sin Mathri.Sin.F32.CR.CellPoly.Gen.ok (fun x hx h => sinf_cell x hx h) m

/-- `Mathri.TMD.cosf_cell`, proved (`Mathri.Cos.F32.CR.CellPoly.TMDProof`). -/
theorem cosf_cell : type_of% Mathri.TMD.cosf_cell := Mathri.TMD.cosf_cell_proved

/-- The CellPoly `cosf` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem cosf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Sin.CosSpec32RM m (Mathri.Cos.F32.CR.CellPoly.Gen.fn.runM m) := by
  rw [show Mathri.Cos.F32.CR.CellPoly.Gen.fn.runM m = Mathri.Sin.scpF m true
      Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E from funext fun x =>
    Mathri.Sin.scpFn_runM m true _ Mathri.Cos.F32.CR.CellPoly.Gen.hashOK _ x]
  exact Mathri.Sin.scpF_cos Mathri.Cos.F32.CR.CellPoly.Gen.ok (fun x hx h => cosf_cell x hx h) m

/-- `Mathri.TMD.tanf_tmd`, proved (`Mathri.Tan.F32.CR.TMDProof`). -/
theorem tanf_tmd : type_of% Mathri.TMD.tanf_tmd := Mathri.TMD.tanf_tmd_proved

/-- `mathri_tanf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem tanf_cr : Mathri.Tan.TanSpecCR
    (Mathri.Tan.tfFn Mathri.Sin.F32.CR.Gen.W Mathri.Tan.F32.Inst.ex "mathri_tanf_cr"
      Mathri.Tan.F32.Inst.exH).run :=
  Mathri.Tan.tfFn_cr Mathri.Tan.F32.Inst.inst Mathri.Tan.F32.Inst.ex _ Mathri.Tan.F32.Inst.ex_ok
    tanf_tmd Mathri.Tan.F32.Inst.hard_ok

/-- `Mathri.TMD.tanf_cell`, proved (`Mathri.Tan.F32.CR.CellPoly.TMDProof`). -/
theorem tanf_cell : type_of% Mathri.TMD.tanf_cell := Mathri.TMD.tanf_cell_proved

/-- The CellPoly `tanf` is correctly rounded in every rounding mode, with no axiom beyond Lean's. -/
theorem tanf_cell_cr (m : Mathri.IR.Mode) :
    Mathri.Tan.TanSpec32RM m (Mathri.Tan.F32.CR.CellPoly.Gen.fn.runM m) := by
  rw [show Mathri.Tan.F32.CR.CellPoly.Gen.fn.runM m = Mathri.Tan.tcpF m
      Mathri.Tan.F32.CR.CellPoly.Data.W Mathri.Tan.F32.CR.CellPoly.Data.E from funext fun x =>
    Mathri.Tan.tcpFn_runM m _ Mathri.Tan.F32.CR.CellPoly.Gen.hashOK _ x]
  exact Mathri.Tan.tcpF_tan Mathri.Tan.F32.CR.CellPoly.Gen.ok (fun x hx h => tanf_cell x hx h) m

end MathriTMD
