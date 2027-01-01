/-
`log2f` correctly rounded in every mode is faithful in every mode: `mathri_log2f_cr` with FMA as a
`p0` program proved in every mode (`Log2Spec32` at `0`). `mathri_log2f_p1` and `_p6`, and
the SPMD versions of `_p5`, `_p16` and `_p19`, with FMA run it outside round-to-nearest (`Mathri.Registry.altModes32`), in place of the slower
`mathri_log2f_p0`.
-/
module

public import Mathri.Log2.Promise
public import Mathri.Log2.F32.CR.LK.Gen
public import Mathri.Log2.F32.CR.LK.GenNoFma
public import Mathri.Log2.F32.P1.Gen
public import Mathri.Log2.F32.P5.Gen
public import Mathri.Log2.F32.P6.Gen
public import Mathri.Log2.F32.P16.Gen
public import Mathri.Log2.F32.P19.Gen
import Mathri.Log2.F32.Spec
import Mathri.Exp2.F32.AnyMode.CREnds

@[expose] public section

namespace Mathri.Log2.F32.CrAlt

open Mathri.F32 FloatLib.Floats

/-- `log2f` correctly rounded in a mode is faithful. -/
theorem log2Spec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32} (h : Log2Spec32RM m f) :
    Log2Spec32 f 0 := by
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hmax : (150 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs (h.1 x hx hpos) ((abs_logb2_le hx hpos).trans hmax)
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_log2f_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that the
printer finds it among the correctly rounded ones. -/
def log2fFma : CertifiedLog2f where
  fn := CR.LK.Gen.fn
  p := 0
  theorem_ := CR.LK.Gen.cr.theorem_
  sound := (funext CR.LK.Gen.fn.runM_nearest : CR.LK.Gen.fn.runM .nearest = CR.LK.Gen.fn.run) ▸
    log2Spec32_of_RM (CR.LK.Gen.spec .nearest)

theorem log2fFma_any (m : Mathri.IR.Mode) : Log2Spec32 (log2fFma.fn.runM m) log2fFma.p :=
  log2Spec32_of_RM (CR.LK.Gen.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem log2f_p1_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P1.Gen.p1.fn.runAlt log2fFma.fn m) 1 :=
  log2f_alt P1.Gen.p1 log2fFma log2fFma_any (by decide) m

theorem log2f_p6_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P6.Gen.p6.fn.runAlt log2fFma.fn m) 6 :=
  log2f_alt P6.Gen.p6 log2fFma log2fFma_any (by decide) m

theorem log2f_p5V_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P5.Gen.p5V.fn.runAlt log2fFma.fn m) 5 :=
  log2f_alt P5.Gen.p5V log2fFma log2fFma_any (show (0 : ℤ) ≤ 5 by decide) m

theorem log2f_p16V_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P16.Gen.p16V.fn.runAlt log2fFma.fn m) 16 :=
  log2f_alt P16.Gen.p16V log2fFma log2fFma_any (show (0 : ℤ) ≤ 16 by decide) m

theorem log2f_p19V_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P19.Gen.p19V.fn.runAlt log2fFma.fn m) 19 :=
  log2f_alt P19.Gen.p19V log2fFma log2fFma_any (show (0 : ℤ) ≤ 19 by decide) m

/-! Without FMA. -/

/-- `mathri_log2f_cr` without FMA as a `p0` program, as `log2fFma`. -/
def log2fNoFma : CertifiedLog2f where
  fn := CR.LK.GenNoFma.fn
  p := 0
  theorem_ := CR.LK.GenNoFma.cr.theorem_
  sound := (funext CR.LK.GenNoFma.fn.runM_nearest :
      CR.LK.GenNoFma.fn.runM .nearest = CR.LK.GenNoFma.fn.run) ▸
    log2Spec32_of_RM (CR.LK.GenNoFma.spec .nearest)

theorem log2fNoFma_any (m : Mathri.IR.Mode) : Log2Spec32 (log2fNoFma.fn.runM m) log2fNoFma.p :=
  log2Spec32_of_RM (CR.LK.GenNoFma.spec m)

theorem log2f_p1_nf_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P1.Gen.p1NoFmaSpmd.fn.runAlt log2fNoFma.fn m) 1 :=
  log2f_alt P1.Gen.p1NoFmaSpmd log2fNoFma log2fNoFma_any (show (0 : ℤ) ≤ 1 by decide) m

theorem log2f_p5_nf_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P5.Gen.p5NoFma.fn.runAlt log2fNoFma.fn m) 5 :=
  log2f_alt P5.Gen.p5NoFma log2fNoFma log2fNoFma_any (show (0 : ℤ) ≤ 5 by decide) m

theorem log2f_p6_nf_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P6.Gen.p6NoFma.fn.runAlt log2fNoFma.fn m) 6 :=
  log2f_alt P6.Gen.p6NoFma log2fNoFma log2fNoFma_any (show (0 : ℤ) ≤ 6 by decide) m

theorem log2f_p16_nf_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P16.Gen.p16NoFma.fn.runAlt log2fNoFma.fn m) 16 :=
  log2f_alt P16.Gen.p16NoFma log2fNoFma log2fNoFma_any (show (0 : ℤ) ≤ 16 by decide) m

theorem log2f_p19_nf_any (m : Mathri.IR.Mode) :
    Log2Spec32 (P19.Gen.p19NoFma.fn.runAlt log2fNoFma.fn m) 19 :=
  log2f_alt P19.Gen.p19NoFma log2fNoFma log2fNoFma_any (show (0 : ℤ) ≤ 19 by decide) m

end Mathri.Log2.F32.CrAlt
