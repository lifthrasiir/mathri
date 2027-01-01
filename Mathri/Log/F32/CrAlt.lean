/-
`logf` correctly rounded in every mode is faithful in every mode: `mathri_logf_cr` with FMA as a
`p0` program proved in every mode (`LogSpec32` at `0`). `mathri_logf_p1` and `_p6`, and
the SPMD versions of `_p5`, `_p16` and `_p19`, with FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in place of the slower
`mathri_logf_p0`.
-/
module

public import Mathri.Log.Promise
public import Mathri.Log.F32.CR.LK.Gen
public import Mathri.Log.F32.CR.LK.GenNoFma
public import Mathri.Log.F32.P1.Gen
public import Mathri.Log.F32.P5.Gen
public import Mathri.Log.F32.P6.Gen
public import Mathri.Log.F32.P16.Gen
public import Mathri.Log.F32.P19.Gen
import Mathri.Log.F32.CR.CellPoly.Spec
import Mathri.Exp2.F32.AnyMode.CREnds

@[expose] public section

namespace Mathri.Log.F32.CrAlt

open Mathri.F32 FloatLib.Floats

/-- `logf` correctly rounded in a mode is faithful. -/
theorem logSpec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : LogSpec32RM m f) :
    LogSpec32 f 0 := by
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hmax : (105 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs (h.1 x hx hpos) ((abs_log_le hx hpos).trans hmax)
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_logf_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that the
printer finds it among the correctly rounded ones. -/
def logfFma : CertifiedLogf where
  fn := CR.LK.Gen.fn
  p := 0
  theorem_ := CR.LK.Gen.cr.theorem_
  sound := (funext CR.LK.Gen.fn.runM_nearest : CR.LK.Gen.fn.runM .nearest = CR.LK.Gen.fn.run) ▸
    logSpec32_of_RM (CR.LK.Gen.spec .nearest)

theorem logfFma_any (m : Mathri.IR.Mode) : LogSpec32 (logfFma.fn.runM m) logfFma.p :=
  logSpec32_of_RM (CR.LK.Gen.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem logf_p1_any (m : Mathri.IR.Mode) :
    LogSpec32 (P1.Gen.p1.fn.runAlt logfFma.fn m) 1 :=
  logf_alt P1.Gen.p1 logfFma logfFma_any (show (0 : ℤ) ≤ 1 by decide) m

theorem logf_p6_any (m : Mathri.IR.Mode) :
    LogSpec32 (P6.Gen.p6.fn.runAlt logfFma.fn m) 6 :=
  logf_alt P6.Gen.p6 logfFma logfFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem logf_p5V_any (m : Mathri.IR.Mode) :
    LogSpec32 (P5.Gen.p5V.fn.runAlt logfFma.fn m) 5 :=
  logf_alt P5.Gen.p5V logfFma logfFma_any (show (0 : ℤ) ≤ 5 by decide) m

theorem logf_p16V_any (m : Mathri.IR.Mode) :
    LogSpec32 (P16.Gen.p16V.fn.runAlt logfFma.fn m) 16 :=
  logf_alt P16.Gen.p16V logfFma logfFma_any (show (0 : ℤ) ≤ 16 by decide) m

theorem logf_p19V_any (m : Mathri.IR.Mode) :
    LogSpec32 (P19.Gen.p19V.fn.runAlt logfFma.fn m) 19 :=
  logf_alt P19.Gen.p19V logfFma logfFma_any (show (0 : ℤ) ≤ 19 by decide) m

/-! Without FMA. -/

/-- `mathri_logf_cr` without FMA as a `p0` program, as `logfFma`. -/
def logfNoFma : CertifiedLogf where
  fn := CR.LK.GenNoFma.fn
  p := 0
  theorem_ := CR.LK.GenNoFma.cr.theorem_
  sound := (funext CR.LK.GenNoFma.fn.runM_nearest :
      CR.LK.GenNoFma.fn.runM .nearest = CR.LK.GenNoFma.fn.run) ▸
    logSpec32_of_RM (CR.LK.GenNoFma.spec .nearest)

theorem logfNoFma_any (m : Mathri.IR.Mode) : LogSpec32 (logfNoFma.fn.runM m) logfNoFma.p :=
  logSpec32_of_RM (CR.LK.GenNoFma.spec m)

theorem logf_p1_nf_any (m : Mathri.IR.Mode) :
    LogSpec32 (P1.Gen.p1NoFmaSpmd.fn.runAlt logfNoFma.fn m) 1 :=
  logf_alt P1.Gen.p1NoFmaSpmd logfNoFma logfNoFma_any (show (0 : ℤ) ≤ 1 by decide) m

theorem logf_p5_nf_any (m : Mathri.IR.Mode) :
    LogSpec32 (P5.Gen.p5NoFma.fn.runAlt logfNoFma.fn m) 5 :=
  logf_alt P5.Gen.p5NoFma logfNoFma logfNoFma_any (show (0 : ℤ) ≤ 5 by decide) m

theorem logf_p6_nf_any (m : Mathri.IR.Mode) :
    LogSpec32 (P6.Gen.p6NoFma.fn.runAlt logfNoFma.fn m) 6 :=
  logf_alt P6.Gen.p6NoFma logfNoFma logfNoFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem logf_p16_nf_any (m : Mathri.IR.Mode) :
    LogSpec32 (P16.Gen.p16NoFma.fn.runAlt logfNoFma.fn m) 16 :=
  logf_alt P16.Gen.p16NoFma logfNoFma logfNoFma_any (show (0 : ℤ) ≤ 16 by decide) m

theorem logf_p19_nf_any (m : Mathri.IR.Mode) :
    LogSpec32 (P19.Gen.p19NoFma.fn.runAlt logfNoFma.fn m) 19 :=
  logf_alt P19.Gen.p19NoFma logfNoFma logfNoFma_any (show (0 : ℤ) ≤ 19 by decide) m

end Mathri.Log.F32.CrAlt
