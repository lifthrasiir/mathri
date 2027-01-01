/-
`log10p1f` correctly rounded in every mode is faithful in every mode: `mathri_log10p1f_cr` with FMA
as a `p0` program proved in every mode (`Log10p1Spec32` at `0`). `mathri_log10p1f_p7`
with FMA runs it outside round-to-nearest (`Mathri.Registry.altModes32`), in place of the slower
`mathri_log10p1f_p0`. The FMA-free `mathri_log10p1f_p7` and `_p17` run the FMA-free
`mathri_log10p1f_cr` in the same way (`altModes32NoFma`).
-/
module

public import Mathri.Log10p1.Promise
public import Mathri.Log10p1.F32.CR.LK.Gen
public import Mathri.Log10p1.F32.P7.Gen
public import Mathri.Log10p1.F32.P17.Gen
public import Mathri.Log10p1.F32.Inst
import Mathri.Log2p1.F32.P0.Spec
import Mathri.Log10.F32.Spec
import Mathri.Exp2.F32.AnyMode.CREnds

@[expose] public section

namespace Mathri.Log10p1.F32.CrAlt

open Mathri.F32 FloatLib.Floats

/-- `log10p1f` correctly rounded in a mode is faithful. -/
theorem log10p1Spec32_of_RM {m : Mathri.IR.Mode} {f : Binary32 → Binary32}
    (h : Log10p1Spec32RM m f) : Log10p1Spec32 f 0 := by
  refine ⟨fun x hx hl => ?_, h.2⟩
  by_cases h0 : val x = 0
  · rw [h.2.2.2.2 x hx h0, h0, show l10p1 0 = 0 by unfold l10p1; rw [add_zero, Real.logb_one],
      sub_zero, abs_zero, zpow_zero, one_mul]
    exact ⟨hx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
  have hmax : (130 : ℝ) ≤ maxR := by rw [maxR, posMax_eq]; norm_num
  have h2 := Log2p1.abs_log2p1_le hx hl
  have hb : |l10p1 (val x)| ≤ 130 := by
    unfold Log2p1.log2p1R at h2
    unfold l10p1
    rw [Log10.logb10_eq, abs_mul, abs_of_pos Log10.lg2_pos]
    nlinarith only [h2, abs_nonneg (Real.logb 2 (1 + val x)), Log10.lg2_pos, Log10.lg2_lt]
  obtain ⟨hf, he⟩ := Exp2.isRound_err_ulp_abs (h.1 x hx hl h0) (hb.trans hmax)
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

/-- `mathri_log10p1f_cr` with FMA as a `p0` program. Its `theorem_` is the `cr` program's, so that
the printer finds it among the correctly rounded ones. -/
def log10p1fFma : CertifiedLog10p1f where
  fn := CR.LK.Gen.fn
  p := 0
  theorem_ := CR.LK.Gen.cr.theorem_
  sound := (funext CR.LK.Gen.fn.runM_nearest : CR.LK.Gen.fn.runM .nearest = CR.LK.Gen.fn.run) ▸
    log10p1Spec32_of_RM (CR.LK.Gen.spec .nearest)

theorem log10p1fFma_any (m : Mathri.IR.Mode) :
    Log10p1Spec32 (log10p1fFma.fn.runM m) log10p1fFma.p :=
  log10p1Spec32_of_RM (CR.LK.Gen.spec m)

/-! The programs that run `cr` outside round-to-nearest keep their promise in every mode. -/

theorem log10p1f_p7_any (m : Mathri.IR.Mode) :
    Log10p1Spec32 (P7.Gen.p7.fn.runAlt log10p1fFma.fn m) 7 :=
  log10p1f_alt P7.Gen.p7 log10p1fFma log10p1fFma_any (show (0 : ℤ) ≤ 7 by decide) m

/-! Without FMA. -/

/-- The FMA-free `mathri_log10p1f_cr` as a `p0` program, as `log10p1fFma`. -/
def log10p1fNoFma : CertifiedLog10p1f where
  fn := Inst.crFn
  p := 0
  theorem_ := Inst.log10p1f_cr.theorem_
  sound := (funext Inst.crFn.runM_nearest : Inst.crFn.runM .nearest = Inst.crFn.run) ▸
    log10p1Spec32_of_RM (Inst.log10p1f_spec .nearest)

theorem log10p1fNoFma_any (m : Mathri.IR.Mode) :
    Log10p1Spec32 (log10p1fNoFma.fn.runM m) log10p1fNoFma.p :=
  log10p1Spec32_of_RM (Inst.log10p1f_spec m)

theorem log10p1f_p7_nf_any (m : Mathri.IR.Mode) :
    Log10p1Spec32 (P7.Gen.p7NoFma.fn.runAlt log10p1fNoFma.fn m) 7 :=
  log10p1f_alt P7.Gen.p7NoFma log10p1fNoFma log10p1fNoFma_any (show (0 : ℤ) ≤ 7 by decide) m

theorem log10p1f_p17_nf_any (m : Mathri.IR.Mode) :
    Log10p1Spec32 (P17.Gen.p17NoFma.fn.runAlt log10p1fNoFma.fn m) 17 :=
  log10p1f_alt P17.Gen.p17NoFma log10p1fNoFma log10p1fNoFma_any (show (0 : ℤ) ≤ 17 by decide) m

end Mathri.Log10p1.F32.CrAlt
