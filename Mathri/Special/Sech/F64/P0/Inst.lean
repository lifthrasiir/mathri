/-
`mathri_sech_p0`, `mathri_csch_p0` and `mathri_coth_p0` (docs/sech.md): the binary64 `sech`, `csch`
and `coth`, faithful with no axiom, on the kernel of the binary64 `exp` with FMA
(`Mathri.Exp.efKer64F`) and without (`Mathri.Exp.efnKer64`), as in `Mathri.Sinh.F64.Inst` and
`Mathri.Sinh.F64.NoFma`.
-/
module

public import Mathri.Special.Sech.F64.Spec
public import Mathri.Special.Sech.F64.Run
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Special.Sech.F64.P0.Inst

open Mathri.Special.Sech Mathri.Exp Mathri.Sinh

/-- The kernel with FMA. -/
theorem good : ChKerGood (efKer64F Exp.F64.Inst.E) :=
  fun _ hx hl hhi => efKer64F_spec Exp.F64.Inst.inst hx hl hhi

/-- The kernel without FMA. -/
theorem goodNf : ChKerGood (efnKer64 Exp.F64.Inst.En) :=
  fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi

theorem sech_run {k : Exp2.Ker64IR} {ker : Exp2.Ker64} (hk : k.Eval ker) (hK : ChKerGood ker)
    (nm name : String) : SechSpec64 (sechFn64 k nm name).run 0 := by
  rw [show (sechFn64 k nm name).run = sechK64 ker from funext (sechFn64_run hk nm name)]
  exact sechK64_spec hK

theorem csch_run {k : Exp2.Ker64IR} {ker : Exp2.Ker64} (hk : k.Eval ker) (hK : ChKerGood ker)
    (nm name : String) : CschSpec64 (cschFn64 k nm name).run 0 := by
  rw [show (cschFn64 k nm name).run = cschK64 ker from funext (cschFn64_run hk nm name)]
  exact cschK64_spec hK

theorem coth_run {k : Exp2.Ker64IR} {ker : Exp2.Ker64} (hk : k.Eval ker) (hK : ChKerGood ker)
    (name : String) : CothSpec64 (cothFn64 k name).run 0 := by
  rw [show (cothFn64 k name).run = cothK64 ker from funext (cothFn64_run hk name)]
  exact cothK64_spec hK

/-- `mathri_sech_p0` with FMA. -/
def sech_p0 : CertifiedSech where
  fn := sechFn64 (efKer64FIR Exp.F64.Inst.E) "sech_big" "mathri_sech_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F64.P0.Inst.sech_p0"
  sound := sech_run (efKer64FIR_Eval _) good _ _

/-- `mathri_sech_p0` without FMA. -/
def sech_p0NoFma : CertifiedSech where
  fn := sechFn64 (efnKer64IR Exp.F64.Inst.En) "sech_big_nf" "mathri_sech_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F64.P0.Inst.sech_p0NoFma"
  sound := sech_run (efnKer64IR_Eval _) goodNf _ _

/-- `mathri_csch_p0` with FMA. -/
def csch_p0 : CertifiedCsch where
  fn := cschFn64 (efKer64FIR Exp.F64.Inst.E) "csch_big" "mathri_csch_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F64.P0.Inst.csch_p0"
  sound := csch_run (efKer64FIR_Eval _) good _ _

/-- `mathri_csch_p0` without FMA. -/
def csch_p0NoFma : CertifiedCsch where
  fn := cschFn64 (efnKer64IR Exp.F64.Inst.En) "csch_big_nf" "mathri_csch_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F64.P0.Inst.csch_p0NoFma"
  sound := csch_run (efnKer64IR_Eval _) goodNf _ _

/-- `mathri_coth_p0` with FMA. -/
def coth_p0 : CertifiedCoth where
  fn := cothFn64 (efKer64FIR Exp.F64.Inst.E) "mathri_coth_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F64.P0.Inst.coth_p0"
  sound := coth_run (efKer64FIR_Eval _) good _

/-- `mathri_coth_p0` without FMA. -/
def coth_p0NoFma : CertifiedCoth where
  fn := cothFn64 (efnKer64IR Exp.F64.Inst.En) "mathri_coth_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F64.P0.Inst.coth_p0NoFma"
  sound := coth_run (efnKer64IR_Eval _) goodNf _

end Mathri.Special.Sech.F64.P0.Inst
