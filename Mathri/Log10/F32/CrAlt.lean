/-
`log10f` correctly rounded in every mode is faithful in every mode: `mathri_log10f_cr` with FMA as
a `p0` program proved in every mode (`Log10Spec32` at `0`). `mathri_log10f_p7`, and the
SPMD versions of `_p5`, `_p17` and `_p20`, with FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in place of the slower
`mathri_log10f_p0`.
-/
module

public import Mathri.Log10.Promise
public import Mathri.Log10.F32.CR.LK.Gen
public import Mathri.Log10.F32.CR.LK.GenNoFma
public import Mathri.Log10.F32.P5.Gen
public import Mathri.Log10.F32.P7.Gen
public import Mathri.Log10.F32.P17.Gen
public import Mathri.Log10.F32.P20.Gen
import Mathri.Log10.F32.Spec
import Mathri.Exp2.F32.AnyMode.CREnds

@[expose] public section

namespace Mathri.Log10.F32.CrAlt

open Mathri.F32 FloatLib.Floats

/-- `log10f` correctly rounded in a mode is faithful. -/
theorem log10Spec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : Log10Spec32RM m f) :
    Log10Spec32 f 0 := by
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hmax : (46 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs (h.1 x hx hpos) ((abs_log10_le hx hpos).trans hmax)
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_log10f_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that
the printer finds it among the correctly rounded ones. -/
def log10fFma : CertifiedLog10f where
  fn := CR.LK.Gen.fn
  p := 0
  theorem_ := CR.LK.Gen.cr.theorem_
  sound := (funext CR.LK.Gen.fn.runM_nearest : CR.LK.Gen.fn.runM .nearest = CR.LK.Gen.fn.run) ▸
    log10Spec32_of_RM (CR.LK.Gen.spec .nearest)

theorem log10fFma_any (m : Mathri.IR.Mode) : Log10Spec32 (log10fFma.fn.runM m) log10fFma.p :=
  log10Spec32_of_RM (CR.LK.Gen.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem log10f_p7_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P7.Gen.p7.fn.runAlt log10fFma.fn m) 7 :=
  log10f_alt P7.Gen.p7 log10fFma log10fFma_any (show (0 : ℤ) ≤ 7 by decide) m

theorem log10f_p5V_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P5.Gen.p5V.fn.runAlt log10fFma.fn m) 5 :=
  log10f_alt P5.Gen.p5V log10fFma log10fFma_any (show (0 : ℤ) ≤ 5 by decide) m

theorem log10f_p17V_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P17.Gen.p17V.fn.runAlt log10fFma.fn m) 17 :=
  log10f_alt P17.Gen.p17V log10fFma log10fFma_any (show (0 : ℤ) ≤ 17 by decide) m

theorem log10f_p20V_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P20.Gen.p20V.fn.runAlt log10fFma.fn m) 20 :=
  log10f_alt P20.Gen.p20V log10fFma log10fFma_any (show (0 : ℤ) ≤ 20 by decide) m

/-! Without FMA. -/

/-- `mathri_log10f_cr` without FMA as a `p0` program, as `log10fFma`. -/
def log10fNoFma : CertifiedLog10f where
  fn := CR.LK.GenNoFma.fn
  p := 0
  theorem_ := CR.LK.GenNoFma.cr.theorem_
  sound := (funext CR.LK.GenNoFma.fn.runM_nearest :
      CR.LK.GenNoFma.fn.runM .nearest = CR.LK.GenNoFma.fn.run) ▸
    log10Spec32_of_RM (CR.LK.GenNoFma.spec .nearest)

theorem log10fNoFma_any (m : Mathri.IR.Mode) : Log10Spec32 (log10fNoFma.fn.runM m) log10fNoFma.p :=
  log10Spec32_of_RM (CR.LK.GenNoFma.spec m)

theorem log10f_p5_nf_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P5.Gen.p5NoFma.fn.runAlt log10fNoFma.fn m) 5 :=
  log10f_alt P5.Gen.p5NoFma log10fNoFma log10fNoFma_any (show (0 : ℤ) ≤ 5 by decide) m

theorem log10f_p7_nf_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P7.Gen.p7NoFma.fn.runAlt log10fNoFma.fn m) 7 :=
  log10f_alt P7.Gen.p7NoFma log10fNoFma log10fNoFma_any (show (0 : ℤ) ≤ 7 by decide) m

theorem log10f_p17_nf_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P17.Gen.p17NoFma.fn.runAlt log10fNoFma.fn m) 17 :=
  log10f_alt P17.Gen.p17NoFma log10fNoFma log10fNoFma_any (show (0 : ℤ) ≤ 17 by decide) m

theorem log10f_p20_nf_any (m : Mathri.IR.Mode) :
    Log10Spec32 (P20.Gen.p20NoFma.fn.runAlt log10fNoFma.fn m) 20 :=
  log10f_alt P20.Gen.p20NoFma log10fNoFma log10fNoFma_any (show (0 : ℤ) ≤ 20 by decide) m

end Mathri.Log10.F32.CrAlt
