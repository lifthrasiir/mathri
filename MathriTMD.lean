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
import Mathri.Exp2.F32.Inst
import Mathri.Exp.F32.CR.TMDProof
import Mathri.Exp.F32.Inst
import Mathri.Log.F32.CR.TMDProof
import Mathri.Log.F32.Inst
import Mathri.Log2.F32.CR.TMDProof
import Mathri.Log2.F32.Inst
import Mathri.Sinh.F32.CR.TMDProof
import Mathri.Sinh.F32.Inst

namespace MathriTMD

/-- `Mathri.TMD.exp2f_tmd`, proved (`Mathri.Exp2.F32.CR.TMDProof`). -/
theorem exp2f_tmd : type_of% Mathri.TMD.exp2f_tmd := Mathri.TMD.exp2f_tmd_proved

/-- `mathri_exp2f_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem exp2f_cr : Mathri.Exp2.Exp2Spec32CR
    (Mathri.Exp2.e2Fn Mathri.Exp2.F32.Inst.W Mathri.Exp2.F32.Inst.ex "mathri_exp2f_cr").run :=
  Mathri.Exp2.e2Fn_cr Mathri.Exp2.F32.Inst.inst Mathri.Exp2.F32.Inst.ex _
    Mathri.Exp2.F32.Inst.ex_ok exp2f_tmd Mathri.Exp2.F32.Inst.hard_ok

/-- `Mathri.TMD.expf_tmd`, proved (`Mathri.Exp.F32.CR.TMDProof`). -/
theorem expf_tmd : type_of% Mathri.TMD.expf_tmd := Mathri.TMD.expf_tmd_proved

/-- `mathri_expf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem expf_cr : Mathri.Exp.ExpSpec32CR
    (Mathri.Exp.efFn Mathri.Exp.F32.Inst.E Mathri.Exp.F32.Inst.ex "mathri_expf_cr").run :=
  Mathri.Exp.efFn_cr Mathri.Exp.F32.Inst.inst Mathri.Exp.F32.Inst.ex _
    Mathri.Exp.F32.Inst.ex_ok expf_tmd Mathri.Exp.F32.Inst.hard_ok

/-- `Mathri.TMD.logf_tmd`, proved (`Mathri.Log.F32.CR.TMDProof`). -/
theorem logf_tmd : type_of% Mathri.TMD.logf_tmd := Mathri.TMD.logf_tmd_proved

/-- `mathri_logf_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem logf_cr : Mathri.Log.LogSpec32CR
    (Mathri.Log.lfFn Mathri.Log.F32.Inst.W Mathri.Log.F32.Inst.ex "mathri_logf_cr").run :=
  Mathri.Log.lfFn_cr Mathri.Log2.F32.Inst.inst Mathri.Log.F32.Inst.ex _
    Mathri.Log.F32.Inst.ex_ok logf_tmd Mathri.Log.F32.Inst.hard_ok

/-- `Mathri.TMD.log2f_tmd`, proved (`Mathri.Log2.F32.CR.TMDProof`). -/
theorem log2f_tmd : type_of% Mathri.TMD.log2f_tmd := Mathri.TMD.log2f_tmd_proved

/-- `mathri_log2f_cr` is correctly rounded, with no axiom beyond Lean's. -/
theorem log2f_cr : Mathri.Log2.Log2Spec32CR
    (Mathri.Log2.l2Fn Mathri.Log2.F32.Inst.W Mathri.Log2.F32.Inst.ex "mathri_log2f_cr").run :=
  Mathri.Log2.l2Fn_cr Mathri.Log2.F32.Inst.inst Mathri.Log2.F32.Inst.ex _
    Mathri.Log2.F32.Inst.ex_ok log2f_tmd Mathri.Log2.F32.Inst.hard_ok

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

end MathriTMD
